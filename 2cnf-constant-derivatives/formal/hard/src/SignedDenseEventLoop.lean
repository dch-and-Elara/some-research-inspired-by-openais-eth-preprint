import SignedDenseEventStep
import SignedSnapshotExact
import ScheduleEndpointWrite

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize.DenseBagScan

open FinalHard.Blocks StackWire ReadTwo SignedLift CopyParity.CNF CNFLayout

def scan : Block 36 := Block.loop (nonempty (firstBanks 8 26 4)) tickStep

theorem rows_step (xs : List NumericInterval) (es : List Nat) (a n : Nat) :
    rows xs es a (n+1) = (if a∈es then [activeIds xs a] else []) ++ rows xs es (a+1) n := by
  by_cases h : a∈es <;> simp [rows,h]

theorem scan_runs (xs : List NumericInterval) (es : List Nat) (n U : Nat)
    (ib : ∀ r ∈ xs, r.id ≤ U ∧ r.enterAt ≤ U ∧ r.stopAt ≤ U)
    (eb : ∀ e ∈ es, e ≤ U) (ilen : (intervalTable xs).length ≤ U)
    (elen : (vertexRecords es).length ≤ U) (xc : xs.length ≤ U) (ec : es.length ≤ U)
    (a : Nat) (o : Word) (c : Nat) (bound : a+n ≤ U) :
    let I := (intervalTable xs).reverse
    let E := (vertexRecords es).reverse
    let bs := rows xs es a n
    ∃ u ≤ (stepBudget U+1)*n+1,
      scan.Run (framed (bodyStore I E es.length a n o c [])) u
        (framed (bodyStore I E es.length (a+n) 0 ((bagTable bs).reverse++o) (c+bs.length) [])) := by
  induction n generalizing a o c with
  | zero =>
    dsimp only
    have stop : nonempty (firstBanks 8 26 4) (tops (framed (bodyStore (intervalTable xs).reverse
      (vertexRecords es).reverse es.length a 0 o c []))) = false := rfl
    exact ⟨1,by omega,by simpa only [Nat.add_zero,rows,show bagTable []=[] from rfl,List.reverse_nil,
      List.nil_append,List.length_nil,scan] using (Block.loop_done (B:=tickStep) stop)⟩
  | succ k ih =>
    let I := (intervalTable xs).reverse
    let E := (vertexRecords es).reverse
    let front := if a∈es then [activeIds xs a] else []
    let rest := rows xs es (a+1) k
    obtain ⟨u,hu,A⟩ := tickStep_runs xs es a k U o c ib eb (by omega) ilen elen xc ec
    obtain ⟨v,hv,B⟩ := ih (a+1) ((bagTable front).reverse++o) (c+front.length) (by omega)
    have on : nonempty (firstBanks 8 26 4) (tops (framed (bodyStore I E es.length a (k+1) o c []))) = true := rfl
    have loop := Block.loop_step on A B
    have fmt : bagTable (rows xs es a (k+1)) = bagTable front ++ bagTable rest := by
      rw [rows_step]; exact List.flatMap_append
    have len : (rows xs es a (k+1)).length = front.length + rest.length := by
      rw [rows_step,List.length_append]
    refine ⟨u+v+1,by rw [Nat.mul_succ]; omega,?_⟩
    dsimp only
    rw [fmt,len,List.reverse_append,List.append_assoc,← Nat.add_assoc c,
      show a+(k+1)=a+1+k by omega]
    exact loop

theorem rows_range (xs : List NumericInterval) (es : List Nat) (a n : Nat) :
    rows xs es a n = ((List.range' a n).filter (fun t => decide (t ∈ es))).map (activeIds xs) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    by_cases h : a∈es <;> simp [rows,List.range'_succ,ih,h]

theorem rows_compact {N L T M : Nat} (W : Walk (Fin N) L T) (edge : Fin M → Fin T) :
    rows (scheduleIntervals W) (scheduleEndpoints W edge) 0 T =
      (List.ofFn (explicitBag (compactWalk W edge))).map (List.map (fun p => (numbering N L p).val)) := by
  rw [← scheduleIntervals_compact,rows_range,← List.range_eq_range']
  have eq : (List.finRange T).map Fin.val = List.range T := by simp
  rw [← eq,List.filter_map,List.map_map]
  rfl

private theorem scalarSize (a : Nat) : a+1 ≤ (scalarRecord (.inr a)).length := by
  simp only [scalarRecord,List.length_cons,ordinalField_marks,List.length_append,marks_len,
    List.length_nil]
  omega

theorem intervalCaps (xs : List NumericInterval) :
    xs.length ≤ (intervalTable xs).length ∧
      ∀ r ∈ xs, r.id ≤ (intervalTable xs).length ∧ r.enterAt ≤ (intervalTable xs).length ∧
        r.stopAt ≤ (intervalTable xs).length := by
  induction xs with
  | nil => exact ⟨Nat.zero_le _,by simp⟩
  | cons r rs ih =>
    have old : (intervalTable (r::rs)).length = (scalarRecord (.inr r.id)).length +
        (scalarRecord (.inr r.enterAt)).length + (scalarRecord (.inr r.stopAt)).length +
        (intervalTable rs).length := by
      simp only [intervalTable,List.flatMap_cons,List.length_append,NumericInterval.word,intervalRecord]
    rw [old]
    have hI := scalarSize r.id
    have hA := scalarSize r.enterAt
    have hB := scalarSize r.stopAt
    constructor
    · rw [List.length_cons]; have := ih.1; omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact ⟨by omega,by omega,by omega⟩
      · have h' := ih.2 v h; obtain ⟨i,j,k⟩ := h'; exact ⟨by omega,by omega,by omega⟩

theorem eventCaps (es : List Nat) :
    ∀ e∈es, e ≤ (vertexRecords es).length := by
  induction es with
  | nil => simp
  | cons a es ih =>
    intro e he
    have x : vertexRecords (a::es) = scalarRecord (.inr a)++vertexRecords es := rfl
    rw [x,List.length_append]
    rcases List.mem_cons.mp he with rfl | h
    · have := scalarSize e; omega
    · exact (ih e h).trans (Nat.le_add_left _ _)

#print axioms scan_runs
#print axioms rows_compact

end WidthPaper.ReductionComplete.Normalize.DenseBagScan