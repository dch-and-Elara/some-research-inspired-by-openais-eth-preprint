import Encoding
import Mathlib.Tactic.FinCases

namespace WidthPaper.Emitter

/-- Executable observation of a fuelled prefix of the primitive-step relation. -/
def evalMachine (m : Machine) (s : Frame m) : Nat → Option (Nat × Word)
  | 0 => none
  | fuel+1 =>
    match m.action s.state (fun i => (s.stack i).head?) with
    | none => some (1, s.stack ⟨1, by omega⟩)
    | some (q, ops) =>
      (evalMachine m ⟨q, fun i => (ops i).apply (s.stack i)⟩ fuel).map
        (fun (t,out) => (t+1,out))

theorem evalMachine_sound {m : Machine} {s : Frame m} {fuel t : Nat} {out : Word}
    (h : evalMachine m s fuel = some (t,out)) : t ≤ fuel ∧ m.Runs s t out := by
  induction fuel generalizing s t out with
  | zero => simp [evalMachine] at h
  | succ fuel ih =>
      cases hact : m.action s.state (fun i => (s.stack i).head?) with
      | none =>
          simp [evalMachine,hact] at h
          rcases h with ⟨rfl,rfl⟩
          exact ⟨by omega, .halt hact⟩
      | some a =>
          obtain ⟨q,ops⟩ := a
          cases htail : evalMachine m ⟨q, fun i => (ops i).apply (s.stack i)⟩ fuel with
          | none => simp [evalMachine,hact,htail] at h
          | some pair =>
              obtain ⟨t',out'⟩ := pair
              simp [evalMachine,hact,htail] at h
              rcases h with ⟨rfl,rfl⟩
              obtain ⟨hle,hr⟩ := ih htail
              exact ⟨by omega, .next hact hr⟩

theorem evalMachine_output {m : Machine} {input out : Word} {fuel : Nat}
    (h : (evalMachine m (m.initial input) fuel).map Prod.snd = some out) :
    ∃ t ≤ fuel, (Program.primitive m).Runs input t out := by
  cases he : evalMachine m (m.initial input) fuel with
  | none => simp [he] at h
  | some p =>
    obtain ⟨t,y⟩ := p
    simp [he] at h
    subst y
    obtain ⟨hle,hr⟩ := evalMachine_sound he
    exact ⟨t, hle, .primitive hr⟩

private def slots {α : Type} (a b c d : α) : Fin 4 → α
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b
  | ⟨2,_⟩ => c
  | ⟨_,_⟩ => d

private abbrev keep := slots StackOp.keep .keep .keep .keep
private abbrev takeBit := slots StackOp.pop .keep .keep .keep

/-- Reads the declared variable numeral without converting it to a natural
or iterating its value. Then it classifies a zero- or one-clause input. -/
def easyReader : Machine where
  work := 2
  states := 11
  start := 0
  action q top :=
    let bit := top 0
    match q.val with
    | 0 =>
      match bit with
      | some true => some (0, slots .pop .keep (.push true) .keep)
      | some false => some (1, takeBit)
      | none => none
    | 1 =>
      match top 2, bit with
      | none, _ => some (2, keep)
      | some _, some _ => some (1, slots .pop .keep .pop .keep)
      | _, _ => none
    | 2 => if bit = some true then some (3, takeBit) else none
    | 3 => if bit = some false then some (4, takeBit) else none
    | 4 =>
      match bit with
      | some false => some (8, takeBit)
      | some true => some (5, takeBit)
      | none => none
    | 5 => if bit = some true then some (6, takeBit) else none
    | 6 =>
      match bit with
      | some true => some (8, takeBit)
      | some false => some (7, takeBit)
      | none => none
    | 7 =>
      match bit with
      | some true => some (8, takeBit)
      | some false => some (9, takeBit)
      | none => none
    | 8 => some (10, slots .keep (.push true) .keep .keep)
    | 9 => some (10, slots .keep (.push false) .keep .keep)
    | _ => none

private def readerFrame (q : Fin 11) (input count : Word) : Frame easyReader :=
  ⟨q, slots input [] count []⟩

private theorem readerStep {q q' : Fin 11} {i c : Word} {a b : StackOp}
    {t : Nat} {y : Word}
    (h : easyReader.action q (fun j => ((readerFrame q i c).stack j).head?) =
      some (q', slots a .keep b .keep))
    (later : easyReader.Runs (readerFrame q' (a.apply i) (b.apply c)) t y) :
    easyReader.Runs (readerFrame q i c) (t+1) y := by
  apply Machine.Runs.next h
  have he : (⟨q', fun j => (slots a .keep b .keep j).apply ((readerFrame q i c).stack j)⟩ :
      Frame easyReader) = readerFrame q' (a.apply i) (b.apply c) := by
    have hs : (fun j => (slots a .keep b .keep j).apply ((readerFrame q i c).stack j)) =
        (readerFrame q' (a.apply i) (b.apply c)).stack := by
      funext j
      fin_cases j <;> rfl
    exact congrArg (fun rs => (⟨q',rs⟩ : Frame easyReader)) hs
  rw [he]
  exact later

private theorem discardDigits (ds suffix : Word) {t : Nat} {ans : Word}
    (later : easyReader.Runs (readerFrame 2 suffix []) t ans) :
    easyReader.Runs (readerFrame 1 (ds ++ suffix) (List.replicate ds.length true))
      (t+1+ds.length) ans := by
  induction ds with
  | nil =>
      simpa using (readerStep (q := 1) (i := suffix) (c := []) (a := .keep) (b := .keep) rfl later)
  | cons b ds ih =>
      simpa [List.replicate_succ, Nat.add_assoc] using
        (readerStep (q := 1) (i := b :: (ds ++ suffix))
          (c := true :: List.replicate ds.length true) (a := .pop) (b := .pop) rfl ih)

private theorem readPrefix (len : Nat) (suffix count : Word) {t : Nat} {ans : Word}
    (later : easyReader.Runs (readerFrame 0 suffix (List.replicate len true ++ count)) t ans) :
    easyReader.Runs (readerFrame 0 (List.replicate len true ++ suffix) count) (t+len) ans := by
  induction len generalizing count with
  | zero => simpa using later
  | succ len ih =>
      have h : easyReader.Runs
          (readerFrame 0 suffix (List.replicate len true ++ true :: count)) t ans := by
        simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using later
      simpa [List.replicate_succ, Nat.add_assoc] using
        (readerStep (q := 0) (i := true :: (List.replicate len true ++ suffix))
          (c := count) (a := .pop) (b := .push true) rfl (ih (true :: count) h))

private theorem skipNumeral (n : Nat) (suffix : Word) {t : Nat} {ans : Word}
    (later : easyReader.Runs (readerFrame 2 suffix []) t ans) :
    easyReader.Runs (easyReader.initial (natWord n ++ suffix))
      (t+2*(Nat.toDigits 2 n).length+2) ans := by
  let ds : Word := (Nat.toDigits 2 n).map (· == '1')
  have hd := discardDigits ds suffix later
  have hsep := readerStep (q := 0) (i := false :: (ds ++ suffix))
    (c := List.replicate ds.length true) (a := .pop) (b := .keep) rfl hd
  have h := readPrefix ds.length (false :: (ds ++ suffix)) [] (by simpa using hsep)
  have hi : easyReader.initial (natWord n ++ suffix) = readerFrame 0 (natWord n ++ suffix) [] := by
    unfold Machine.initial readerFrame
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [hi]
  have hc : t+1+(Nat.toDigits 2 n).length+1+(Nat.toDigits 2 n).length =
      t+2*(Nat.toDigits 2 n).length+2 := by omega
  simpa [natWord,ds,List.append_assoc,hc] using h

def easyAnswer : List (List (Literal n)) → Bool
  | [] => true
  | c :: _ => c.length != 0

private theorem readSmallTail (cs : List (List (Literal n))) (hc : cs.length ≤ 1)
    (hsize : ∀ c ∈ cs, c.length ≤ 3) :
    ∃ t ≤ 10, easyReader.Runs (readerFrame 2 (listWord (listWord literalWord) cs) [])
      t [easyAnswer cs] := by
  have z : natWord 0 = [true,false,false] := by decide
  have o : natWord 1 = [true,false,true] := by decide
  have two : natWord 2 = [true,true,false,true,false] := by decide
  have three : natWord 3 = [true,true,false,true,true] := by decide
  rcases cs with _ | ⟨c, cs⟩
  · simp only [listWord, List.length_nil, List.flatMap_nil, List.append_nil, z, easyAnswer]
    exact ⟨5, by decide, (evalMachine_sound (fuel := 10) (by rfl)).2⟩
  cases cs with
  | cons c' cs => simp at hc
  | nil =>
    have hlen := hsize c (by simp)
    have hcases : c.length = 0 ∨ c.length = 1 ∨ c.length = 2 ∨ c.length = 3 := by omega
    simp only [listWord, List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, easyAnswer]
    rcases hcases with h | h | h | h
    · rw [h]
      simp only [z,o,List.cons_append,List.nil_append]
      exact ⟨8, by decide, (evalMachine_sound (fuel := 10) (by rfl)).2⟩
    · rw [h]
      simp only [o,List.cons_append,List.nil_append]
      exact ⟨8, by decide, (evalMachine_sound (fuel := 10) (by rfl)).2⟩
    · rw [h]
      simp only [o,two,List.cons_append,List.nil_append]
      exact ⟨7, by decide, (evalMachine_sound (fuel := 10) (by rfl)).2⟩
    · rw [h]
      simp only [o,three,List.cons_append,List.nil_append]
      exact ⟨7, by decide, (evalMachine_sound (fuel := 10) (by rfl)).2⟩

/-- Uniform over arbitrary declared variable counts and literal indices.
The delimiter and all declared-count digits are handled by primitive steps. -/
theorem easy_reader_run (s : SAT3) (hsmall : s.clauses.length ≤ 1) :
    ∃ t ≤ s.word.length+12,
      (Program.primitive easyReader).Runs s.word t [easyAnswer s.clauses] := by
  obtain ⟨t,ht,hr⟩ := readSmallTail s.clauses hsmall s.sizeClause
  refine ⟨t+2*(Nat.toDigits 2 s.n).length+2, ?_, .primitive (skipNumeral s.n _ hr)⟩
  simp only [SAT3.word,natWord,List.length_append,List.length_replicate,List.length_cons,
    List.length_map,List.length_nil]
  omega

theorem easy_iff_sat (s : SAT3) (h : s.clauses.length ≤ 1) :
    easyAnswer s.clauses = true ↔ s.yes := by
  rcases s with ⟨n,cs,hsize⟩
  rcases cs with _ | ⟨c, cs⟩
  · simp [easyAnswer, SAT3.yes]
  cases cs with
  | cons c' cs => simp at h
  | nil =>
    cases c with
    | nil => simp [easyAnswer, SAT3.yes]
    | cons l ls =>
      constructor
      · intro _
        refine ⟨fun _ => l.sign, ?_⟩
        intro c hc
        obtain rfl := List.mem_singleton.mp hc
        exact ⟨l, by simp, by simp [Literal.eval]⟩
      · intro _
        simp [easyAnswer]

end WidthPaper.Emitter
