import ReductionHeaderWords
import StackScans
import ReadTwoStackLookup

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.DenseInput

open FinalHard.Blocks ReadTwo

/-- A clause starts with its two-bit arity, least significant bit first.
Each literal then contributes its sign and a tagged MSB-first ID.
The input register still holds the exact untouched raw suffix. -/
def arityBits (n : Nat) : Word := [n % 2 == 1, n / 2 == 1]

def literalRecord {n : Nat} (l : Literal n) : Word :=
  l.sign :: StackLookup.field (StackHeader.payload l.index.val)

def clauseRecord {n : Nat} (c : List (Literal n)) : Word :=
  arityBits c.length ++ c.flatMap literalRecord

def records {n : Nat} (cs : List (List (Literal n))) : Word := cs.flatMap clauseRecord

/-- Registers: input 0, reverse output 3, remaining literals 2,
temporary width counter 4. Banks 1, 5 and 6 are kept. -/
def view (base : Store 5) (input output literals ticks : Word) : Store 5 := fun j =>
  if j.val = 0 then input else if j.val = 3 then output else if j.val = 2 then literals
  else if j.val = 4 then ticks else base j

private def ops (i o c t : StackOp) (j : Bank 5) : StackOp :=
  if j.val = 0 then i else if j.val = 3 then o else if j.val = 2 then c
  else if j.val = 4 then t else .keep

/-- Sign, length prefix, then the paired bits of one tagged key.
The loop which calls this block has already read the clause arity. -/
abbrev literal : Block 5 where
  states := 6
  entry := 0
  action q v :=
    let go (q' : Fin 6) (i o c t : StackOp) := some (q',ops i o c t)
    match q.val, v 0 with
    | 0, some b => go 1 .pop (.push b) .pop .keep
    | 1, some true => go 1 .pop .keep .keep (.push true)
    | 1, some false => go 2 .pop .keep .keep .keep
    | 2, _ =>
      if (v 4).isNone then go 5 .keep (.push false) .keep .keep
      else go 3 .keep (.push true) .keep .pop
    | 3, some b => go 2 .pop (.push b) .keep .keep
    | _, _ => none

private theorem step {B : Block 5} {base : Store 5} {q q' : Fin B.states}
    {i o c t : Word} {a b d e : StackOp} {n : Nat} {out : Store 5}
    (h : B.action q (tops (view base i o c t)) = some (q',ops a b d e))
    (hr : B.Exec q' (view base (a.apply i) (b.apply o) (d.apply c) (e.apply t)) n out) :
    B.Exec q (view base i o c t) (n+1) out := by
  apply Block.Exec.step h
  have eq : update (ops a b d e) (view base i o c t) =
      view base (a.apply i) (b.apply o) (d.apply c) (e.apply t) := by
    funext j
    fin_cases j <;> rfl
  rwa [eq]

private theorem emitDigits (base : Store 5) (ds tail acc todo : Word) :
    literal.Exec 2 (view base (ds++tail) acc todo (marks ds.length))
      (2*ds.length+2)
      (view base tail ((StackLookup.field ds).reverse ++ acc) todo []) := by
  induction ds generalizing acc with
  | nil =>
    have go : literal.action 2 (tops (view base tail acc todo [])) =
        some (5,ops .keep (.push false) .keep .keep) := by cases tail <;> rfl
    exact step go (.done (by cases tail <;> rfl))
  | cons b bs ih =>
    have hd := step (B := literal) (q := 3) (q' := 2)
      (i := b::(bs++tail)) (o := true::acc) (c := todo) (t := marks bs.length)
      (a := .pop) (b := .push b) (d := .keep) (e := .keep) rfl (ih (b::true::acc))
    have ht := step (B := literal) (q := 2) (q' := 3)
      (i := b::(bs++tail)) (o := acc) (c := todo) (t := true::marks bs.length)
      (a := .keep) (b := .push true) (d := .keep) (e := .pop) rfl hd
    have times : 2*bs.length+2+1+1 = 2*(b::bs).length+2 := by simp; omega
    simpa only [marks_cons,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,StackLookup.field,times] using ht

private theorem countPrefix (base : Store 5) (n : Nat) (tail acc todo count : Word)
    {t : Nat} {out : Store 5}
    (h : literal.Exec 1 (view base tail acc todo (marks n ++ count)) t out) :
    literal.Exec 1 (view base (marks n ++ tail) acc todo count) (t+n) out := by
  induction n generalizing count with
  | zero => exact h
  | succ n ih =>
    have eq : marks (n+1) ++ count = marks n ++ true::count := by
      simp [marks,List.replicate_succ',List.append_assoc]
    rw [eq] at h
    exact step (B := literal) (q' := 1) (a := .pop) (b := .keep) (d := .keep)
      (e := .push true) rfl (ih (true::count) h)

theorem literal_runs {n : Nat} (base : Store 5) (l : Literal n)
    (tail acc todo : Word) (tick : Bool) :
    literal.Run (view base (literalWord l ++ tail) acc (tick::todo) [])
      (3*(StackHeader.payload l.index.val).length+4)
      (view base tail ((literalRecord l).reverse++acc) todo []) := by
  let ds := StackHeader.payload l.index.val
  have dsWord : natWord l.index.val ++ tail = marks ds.length ++ false::(ds++tail) := by
    simp [natWord,marks,ds,StackHeader.payload,List.append_assoc]
  have hr := emitDigits base ds tail (l.sign::acc) todo
  have gate := step (B := literal) (q := 1) (q' := 2)
    (i := false::(ds++tail)) (o := l.sign::acc) (c := todo) (t := marks ds.length)
    (a := .pop) (b := .keep) (d := .keep) (e := .keep) rfl hr
  have pref := countPrefix base ds.length (false::(ds++tail)) (l.sign::acc) todo []
    (by simpa only [List.append_nil] using gate)
  have sign := step (B := literal) (q := 0) (q' := 1)
    (i := l.sign::(marks ds.length ++ false::(ds++tail))) (o := acc) (c := tick::todo) (t := [])
    (a := .pop) (b := .push l.sign) (d := .pop) (e := .keep) rfl pref
  have times : 2*ds.length+2+1+ds.length+1 = 3*ds.length+4 := by omega
  rw [times,← dsWord] at sign
  simpa only [literalWord,literalRecord,List.cons_append,List.reverse_cons,
    List.append_assoc,List.singleton_append,ds] using sign

def emitLiterals : Block 5 := Block.loop (nonempty 2) literal

theorem literals_runs {n : Nat} (base : Store 5) (cs : List (Literal n)) (tail acc : Word) :
    ∃ t ≤ 3*(cs.flatMap literalWord).length+1,
      emitLiterals.Run (view base (cs.flatMap literalWord ++ tail) acc (marks cs.length) []) t
        (view base tail ((cs.flatMap literalRecord).reverse++acc) [] []) := by
  induction cs generalizing acc with
  | nil => exact ⟨1,by simp,Block.loop_done rfl⟩
  | cons a as ih =>
    obtain ⟨t,ht,hr⟩ := ih ((literalRecord a).reverse++acc)
    have raw := literal_runs base a (as.flatMap literalWord ++ tail) acc (marks as.length) true
    have run := Block.loop_step (cond := nonempty 2) rfl raw hr
    have hlen : (StackHeader.payload a.index.val).length+2 ≤ (literalWord a).length := by
      simp [literalWord,natWord,StackHeader.payload]
    refine ⟨3*(StackHeader.payload a.index.val).length+4+t+1,?_,?_⟩
    · simp only [List.flatMap_cons,List.length_append]
      omega
    · simpa only [List.flatMap_cons,List.append_assoc,List.reverse_append, List.length_cons,
        ← marks_cons] using run

#print axioms literal_runs
#print axioms literals_runs

end WidthPaper.ReductionComplete.DenseInput

