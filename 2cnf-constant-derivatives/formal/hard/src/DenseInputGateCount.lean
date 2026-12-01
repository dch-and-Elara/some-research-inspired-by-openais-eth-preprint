import DenseNormalizeRegisters
import DenseRowsFromSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

/-- One per surviving dense input coordinate. Both parts of a physical
rank record are parsed before a mark is counted. -/
private abbrev skipField : Block 12 :=
  (readTagAt 0 2 7 (by decide) (by decide) (by decide)).seq (clear 7)

def countRow : Block 12 :=
  skipField.seq (skipField.seq (changeOne 1 (.push true)))
def countRows : Block 12 := Block.loop (nonempty 0) countRow

private def countState (input marksWord : Word) : Store 12 := fun j =>
  if j = 0 then input else if j = 1 then marksWord else []

private theorem skip_tag (key tail acc : Word) :
    skipField.Run
      (countState (StackLookup.field key++tail) acc) (5*key.length+3) (countState tail acc) := by
  let start := countState (StackLookup.field key++tail) acc
  let mid := put (countState tail acc) 7 key.reverse
  have r := readTagAt_runs 0 2 7 (by decide) (by decide) (by decide) start key tail rfl
  have er : put (put start 0 tail) 7 (key.reverse++start 7) = mid := by
    funext j
    fin_cases j <;> simp [start,mid,countState,put]
  rw [er] at r
  have c := clear_run 7 mid
  have e : mid 7 = key.reverse := put_here ..
  rw [e,List.length_reverse] at c
  have f : put mid 7 [] = countState tail acc := by
    funext j
    fin_cases j <;> rfl
  rw [f] at c
  have h := Block.seq_run r c
  have time : 2*key.length+2+(3*key.length+1) = 5*key.length+3 := by omega
  rwa [time] at h

private theorem countRow_runs (key value tail acc : Word) :
    ∃ t ≤ 4*(StackLookup.record (key,value)).length,
      countRow.Run (countState (StackLookup.record (key,value)++tail) acc) t
        (countState tail (true::acc)) := by
  let a := StackLookup.field value ++ tail
  have one := skip_tag key a acc
  have two := skip_tag value tail acc
  have three := changeOne_run (k:=12) 1 (.push true) (countState tail acc)
  have ee : put (countState tail acc) 1 (StackOp.apply (.push true) (countState tail acc 1)) =
      countState tail (true::acc) := by
    funext j
    fin_cases j <;> rfl
  rw [ee] at three
  have h := Block.seq_run one (Block.seq_run two three)
  refine ⟨5*key.length+3+(5*value.length+3+2),?_,?_⟩
  · simp only [StackLookup.record,List.length_append,field_length]
    omega
  · simpa only [StackLookup.record,List.append_assoc,a] using h
theorem countRows_runs (xs : List (Word × Word)) (acc : Word) :
    let R := xs.flatMap StackLookup.record
    ∃ t ≤ 5*R.length+1, countRows.Run (countState R acc) t
      (countState [] (marks xs.length++acc)) := by
  dsimp only
  induction xs generalizing acc with
  | nil => exact ⟨1,by simp,Block.loop_done rfl⟩
  | cons p xs ih =>
    obtain ⟨u,hu,hr⟩ := countRow_runs p.1 p.2 (xs.flatMap StackLookup.record) acc
    obtain ⟨v,hv,rs⟩ := ih (true::acc)
    have more : nonempty 0 (tops (countState
        (StackLookup.record p++xs.flatMap StackLookup.record) acc)) = true := by
      rcases p with ⟨key,val⟩
      cases key <;> rfl
    have hr' : countRow.Run
        (countState (StackLookup.record p++xs.flatMap StackLookup.record) acc) u
        (countState (xs.flatMap StackLookup.record) (true::acc)) := hr
    have h := Block.loop_step (cond:=nonempty 0) more hr' rs
    refine ⟨u+v+1,?_,?_⟩
    · have len : 1 ≤ (StackLookup.record p).length := by
        simp only [StackLookup.record,List.length_append,field_length]
        omega
      change u ≤ 4*(StackLookup.record p).length at hu
      simp only [List.flatMap_cons,List.length_append]
      omega
    · have out : marks xs.length++true::acc = marks (p::xs).length++acc := by
          calc
          marks xs.length ++ true::acc = marks xs.length ++ (marks 1 ++ acc) := rfl
          _ = marks (xs.length+1) ++ acc := by rw [← List.append_assoc,marks_concat]
          _ = marks (p::xs).length ++ acc := rfl
      rw [out] at h
      exact h

def countRowsProgram : Program := .primitive countRows.machine

theorem countRowsProgram_runs (xs : List (Word × Word)) :
    let R := xs.flatMap StackLookup.record
    ∃ t ≤ 5*R.length+1, countRowsProgram.Runs R t (marks xs.length) := by
  dsimp only
  obtain ⟨t,ht,h⟩ := countRows_runs xs []
  simp only [List.append_nil] at h
  have initial : countRows.machine.initial (xs.flatMap StackLookup.record) =
      ⟨countRows.entry,countState (xs.flatMap StackLookup.record) []⟩ := by
    unfold Machine.initial
    apply congrArg (fun st : Store 12 => (⟨countRows.entry,st⟩ : Frame countRows.machine))
    funext j
    fin_cases j <;> rfl
  refine ⟨t,ht,.primitive ?_⟩
  rw [initial]
  exact h.physical

private theorem output_size {m : Machine} {f : Frame m} {t : Nat} {out : Word}
    (h : m.Runs f t out) : out.length ≤ (f.stack 1).length+t := by
  induction h with
  | halt _ => exact Nat.le_succ _
  | @next f state op t out h tail ih =>
    have changeOneBit : ((op 1).apply (f.stack 1)).length ≤ (f.stack 1).length+1 := by
      cases op 1 with
      | keep => exact Nat.le_succ _
      | push b => exact le_rfl
      | pop =>
        cases f.stack 1 with
        | nil => decide
        | cons b bs => change bs.length ≤ bs.length+1+1; omega
    change out.length ≤ ((op 1).apply (f.stack 1)).length+t at ih
    omega

private theorem rowCount (keys : List Word) (i : Nat) :
    (DenseTable.rows keys i).length = keys.length := by
  induction keys generalizing i with
  | nil => rfl
  | cons k keys ih =>
    simp only [DenseTable.rows,List.length_cons,ih]

/-- Produce the number of dense source coordinates for the gate stage,
in its unary counter encoding. -/
def gateInputCountMachine : Machine :=
  StackWire.flatten (rowsFromSource.then countRowsProgram)

theorem gateInputCountMachine_runs (s : SAT3) :
    let L := s.word.length
    let P := 4033*L+52+(sortStepCost L L+1)*L+18*(L*(2*L+1))+(27*L+7)*(3*L)
    ∃ t ≤ 6*P+2, gateInputCountMachine.Runs (gateInputCountMachine.initial s.word) t
      (marks (CanonicalTrace.source s).n) := by
  dsimp only
  obtain ⟨a,ha,ar⟩ := rowsFromSource_runs s
  obtain ⟨a',ha',raw⟩ := StackWire.flatten_runs ar
  have len := output_size raw
  have empty : ((StackWire.flatten rowsFromSource).initial s.word).stack 1 = [] := rfl
  rw [empty,List.length_nil,Nat.zero_add] at len
  obtain ⟨b,hb,br⟩ := countRowsProgram_runs (DenseTable.rows (DenseRank.sparseKeys s) 0)
  have cnt : (DenseRank.sparseKeys s).length = (CanonicalTrace.source s).n := by
    simp only [DenseRank.sparseKeys,List.length_map,CanonicalTrace.source,Emitter.canonicalDense]
  rw [rowCount,cnt] at br
  have run : (rowsFromSource.then countRowsProgram).Runs s.word (a+1+b) (marks (CanonicalTrace.source s).n) :=
    .then ar br
  obtain ⟨t,ht,result⟩ := StackWire.flatten_runs run
  change b ≤ 5*(DenseTable.rowWire (DenseRank.sparseKeys s) 0).length+1 at hb
  refine ⟨t,?_,result⟩
  omega
#print axioms countRows_runs
#print axioms countRowsProgram_runs
#print axioms gateInputCountMachine_runs

end WidthPaper.ReductionComplete.Normalize

