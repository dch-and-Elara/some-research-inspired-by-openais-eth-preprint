import ReadTwoRawHeaderEntry
import ReadTwoIdRange
import ReadTwoBinaryCounter
import ReadTwoRawKeys

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false

open StackCanonical
open StackRawKeys (key)

abbrev NumLiteral := Bool × Word
abbrev NumClause := List NumLiteral

def recordOf {n : Nat} (l : Literal n) : NumLiteral := (l.sign,key l.index)

def numberWord (ds : Word) : Word :=
  List.replicate ds.length true ++ [false] ++ ds

theorem numberWord_payload (n : Nat) : numberWord (StackHeader.payload n) = natWord n := rfl

def encodeNumLiteral (l : NumLiteral) : Word := l.1 :: numberWord l.2

def readCanonical : Reader Word := fun w => do
  let (ds,tail) ← StackNat.readField w
  if canonical ds then some (ds,tail) else none

theorem readCanonical_encoded (n : Nat) (w : Word) :
    readCanonical (natWord n++w) = some (StackHeader.payload n,w) := by
  have h : natWord n++w = List.replicate (StackHeader.payload n).length true ++
      false::(StackHeader.payload n++w) := by
    simp [natWord,StackHeader.payload,List.append_assoc]
  rw [h]
  simp [readCanonical,StackNat.readField,readPrefixLength_encoded,payload_canonical]

theorem readCanonical_exact {w ds tail : Word} (h : readCanonical w = some (ds,tail)) :
    canonical ds = true ∧ w = numberWord ds ++ tail := by
  unfold readCanonical at h
  cases e : StackNat.readField w with
  | none => simp [e] at h
  | some p =>
    obtain ⟨v,t⟩ := p
    by_cases hc : canonical v = true
    · simp [e,hc] at h
      rcases h with ⟨rfl,rfl⟩
      have hd : dropCanonical w = some t := by simp [dropCanonical,e,hc]
      obtain ⟨n,hn⟩ := (dropCanonical_some w t).mp hd
      have hi := readCanonical_encoded n t
      rw [← hn] at hi
      have he : readCanonical w = some (v,t) := by simp [readCanonical,e,hc]
      have hds : v = StackHeader.payload n := congrArg Prod.fst (Option.some.inj (he.symm.trans hi))
      exact ⟨hc,by rw [hds,numberWord_payload,← hn]⟩
    · simp [e,hc] at h

def readNumLiteral (limit : Word) : Reader NumLiteral
  | [] => none
  | sign::w => do
    let (ds,tail) ← readCanonical w
    if StackIdRange.less (false,false) ds limit then some ((sign,ds),tail) else none

def readNumClause (limit : Word) : Reader NumClause := fun w => do
  let (arity,tail) ← readCanonical w
  match arity with
  | [false] => some ([],tail)
  | [true] => do
      let (l,tail) ← readNumLiteral limit tail
      return ([l],tail)
  | [true,false] => do
      let (l,tail) ← readNumLiteral limit tail
      let (r,tail) ← readNumLiteral limit tail
      return ([l,r],tail)
  | _ => none

theorem readNumLiteral_encoded {n : Nat} (l : Literal n) (tail : Word) :
    readNumLiteral (StackHeader.payload n) (literalWord l++tail) = some (recordOf l,tail) := by
  have less := StackIdRange.less_correct (key l.index) (StackHeader.payload n)
    (payload_canonical _) (payload_canonical _)
  have value (n : Nat) : readDigits 0 (StackHeader.payload n) = n :=
    toDigits_read n
  have hlt : StackIdRange.less (false,false) (key l.index) (StackHeader.payload n) = true := by
    unfold key at less ⊢
    rw [value,value] at less
    rw [less]
    exact decide_eq_true l.index.isLt
  have h : literalWord l++tail = l.sign::(natWord l.index.val++tail) := rfl
  rw [h]
  simp [readNumLiteral,readCanonical_encoded,recordOf,show StackHeader.payload l.index.val = key l.index from rfl,hlt]

theorem readNumClause_encoded {n : Nat} (c : Clause n) (h : c.length ≤ 2) (tail : Word) :
    readNumClause (StackHeader.payload n) (listWord literalWord c++tail) =
      some (c.map recordOf,tail) := by
  have e₀ : StackHeader.payload 0 = [false] := rfl
  have e₁ : StackHeader.payload 1 = [true] := rfl
  have e₂ : StackHeader.payload 2 = [true,false] := rfl
  obtain _ | ⟨l,_ | ⟨r,_ | ⟨s,t⟩⟩⟩ := c
  · simp [readNumClause,listWord,readCanonical_encoded,e₀]
  · simp [readNumClause,listWord,List.append_assoc,readCanonical_encoded,e₁,readNumLiteral_encoded]
  · simp [readNumClause,listWord,List.append_assoc,readCanonical_encoded,e₂,readNumLiteral_encoded]
  · simp at h

/-- Functional invariant for the eventual validator. The declaration is
kept in binary and the recursive budget counts actual input bits. -/
def readNumBody (limit : Word) : Nat → Nat → Word → Option (List NumClause)
  | 0, remaining, w => if remaining = 0 ∧ w = [] then some [] else none
  | fuel+1, remaining, w =>
    if remaining = 0 then if w = [] then some [] else none
    else do
      let (c,t) ← readNumClause limit w
      let rest ← readNumBody limit fuel (remaining-1) t
      return c::rest

theorem readNumBody_encoded {n : Nat} (cs : List (Clause n)) (h : ∀ c ∈ cs, c.length ≤ 2)
    (fuel : Nat) (hf : cs.length ≤ fuel) :
    readNumBody (StackHeader.payload n) fuel cs.length (cs.flatMap (listWord literalWord)) =
      some (cs.map (List.map recordOf)) := by
  induction cs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons c cs ih =>
    cases fuel with
    | zero => simp at hf
    | succ rest =>
      have hs : cs.length ≤ rest := by simpa using hf
      have eq := ih (fun r hr => h r (by simp [hr])) rest hs
      simp [readNumBody,readNumClause_encoded c (h c (by simp)),eq]

def readNumbers (w : Word) : Option (Word × Word × List NumClause) := do
  let (n,w) ← readCanonical w
  let (k,w) ← readCanonical w
  let (c,body) ← readCanonical w
  let cs ← readNumBody n body.length (readDigits 0 c) body
  return (n,k,cs)

theorem readNumbers_encoded (x : Raw2CNF) :
    readNumbers x.word = some (StackHeader.payload x.n,StackHeader.payload x.budget,
      x.clauses.map (List.map recordOf)) := by
  have hs (cs : List (Clause x.n)) : cs.length ≤ (cs.flatMap (listWord literalWord)).length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have hpos : 1 ≤ (listWord literalWord c).length := by
        simp only [listWord,natWord,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
        omega
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have count : readDigits 0 (StackHeader.payload x.clauses.length) = x.clauses.length := toDigits_read _
  have eq := readNumBody_encoded x.clauses x.arity _ (hs x.clauses)
  simp [listWord] at eq
  simp [readNumbers,Raw2CNF.word,listWord,List.append_assoc,readCanonical_encoded,count,eq]
#print axioms readCanonical_exact
#print axioms readNumClause_encoded
#print axioms readNumbers_encoded
end WidthPaper.ReadTwo.Complete
