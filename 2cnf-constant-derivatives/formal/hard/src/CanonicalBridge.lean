import CanonicalSchedule
import OutputOrder
import DenseSAT

namespace WidthPaper.Emitter

open CNFTrace CNFCompiler Crown

def numericRead (inputs : Nat) (a : Nat → Bool) (values : List Bool) (r : Nat) : Bool :=
  if r < inputs then a r else values[r-inputs]?.getD false

def evaluateSchedule (a : Nat → Bool) (net : ScheduledNet) : Bool :=
  let values := net.gates.toList.foldl
    (fun z gate => z ++ [gate.eval (numericRead net.inputs a z)]) []
  numericRead net.inputs a values net.output

theorem numericRead_register {I : Type} (rank : I → Nat) {inputs : Nat}
    (well : ∀ i, rank i < inputs) (a : Nat → Bool) (z : List Bool) (r : CNFTrace.Register I) :
    numericRead inputs a z (registerNumber rank inputs r) =
      CNFTrace.read (a ∘ rank) z r := by
  cases r with
  | inl i => simp [numericRead,registerNumber,CNFTrace.read,well i]
  | inr j =>
    have h : ¬ inputs+j < inputs := by omega
    simp [numericRead,registerNumber,CNFTrace.read,h]

private theorem number_fold {I : Type} (rank : I → Nat) {inputs : Nat}
    (well : ∀ i, rank i < inputs) (a : Nat → Bool) (t : Table I) (z : List Bool) :
    (t.map (numberGate (registerNumber rank inputs))).foldl
      (fun acc gate => acc ++ [gate.eval (numericRead inputs a acc)]) z =
      t.foldl (fun acc gate => acc ++ [gate.eval (CNFTrace.read (a ∘ rank) acc)]) z := by
  induction t generalizing z with
  | nil => rfl
  | cons g t ih =>
    simp only [List.map_cons,List.foldl_cons,ih,numberGate_eval]
    have h : numericRead inputs a z ∘ registerNumber rank inputs = CNFTrace.read (a ∘ rank) z :=
      funext (numericRead_register rank well a z)
    rw [h]

private theorem model_prefix {I : Type} [DecidableEq I] {a : I → Bool}
    {t : Table I} {z : List Bool} (hm : Model a t z) (k : Nat) (hk : k ≤ t.length) :
    (t.take k).foldl (fun acc gate => acc ++ [gate.eval (CNFTrace.read a acc)]) [] = z.take k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ht : k < t.length := by omega
    have hz : k < z.length := by have := hm.1; omega
    rw [List.take_succ_eq_append_getElem ht,List.foldl_append,ih ht.le,
      List.foldl_cons,List.foldl_nil,List.take_succ_eq_append_getElem hz]
    have he := hm.2.2 ⟨k,ht⟩
    simp only [List.get_eq_getElem,List.getElem?_eq_getElem hz,Option.getD_some] at he
    rw [← he]

private theorem evaluateSchedule_model {I : Type} [DecidableEq I] (rank : I → Nat) {inputs : Nat}
    (well : ∀ i, rank i < inputs) (a : Nat → Bool) (t : Table I) (r : CNFTrace.Register I)
    (z : List Bool) (hm : Model (a ∘ rank) t z) :
    evaluateSchedule a (numberSchedule rank inputs (r,t)) =
      CNFTrace.read (a ∘ rank) z r := by
  have fold := model_prefix hm t.length le_rfl
  rw [List.take_length,hm.1,List.take_length] at fold
  simp only [evaluateSchedule,numberSchedule,List.toList_toArray]
  rw [number_fold rank well,fold,numericRead_register rank well]

private theorem publicRankOne_bound (i : AddrVars (Fin n) (Fin k)) :
    publicRankOne i < 2*n+k := by
  rcases i with ⟨i,b⟩ | j
  · have hi := i.isLt
    cases b <;> simp [publicRankOne, bitRank] <;> omega
  · have hj := j.isLt
    simp [publicRankOne]

private theorem publicRankZero_bound (i : ZeroVars (Fin n) (Fin k)) :
    publicRankZero i < 2*n+k+1 := by
  cases i with
  | inl v => exact (publicRankOne_bound v).trans_le (Nat.le_succ _)
  | inr v => simp [publicRankZero]

/-- On every numeric input assignment, the one-target gate array built
by the emitter evaluates to the addressed function for the same padded rows. -/
theorem numbered_one_value (p : SAT3) (h : 0 < (normalized p).length) (a : Nat → Bool) :
    b (evaluateSchedule a (scheduledNet p false h)) =
      ClauseAddress.gadget (addressed p h) (trueSet (a ∘ publicRankOne)) := by
  let assignment := a ∘ publicRankOne (n := p.n) (k := addressWidth p)
  obtain ⟨z,_,hm,hout⟩ :=
    programOne_sim assignment [] (onePins p.n (addressWidth p)) (rowClause p h)
      [] [] (Extends.refl _) (model_nil assignment)
  rw [scheduledNet_one]
  have he : evaluateSchedule a (numberSchedule publicRankOne (2*p.n+addressWidth p) (emittedOne p h)) =
      CNFTrace.read assignment z (emittedOne p h).1 :=
    evaluateSchedule_model publicRankOne publicRankOne_bound a _ _ _ hm
  rw [he]
  exact hout.read_b.trans (by
    simpa only [readBits_trueSet,assignment] using valueOne_source p h (trueSet assignment))

/-- The zero-target gate array uses the same cached address rows and the
distinct tagged zero guard of the certified trace. -/
theorem numbered_zero_value (p : SAT3) (h : 0 < (normalized p).length) (a : Nat → Bool) :
    b (evaluateSchedule a (scheduledNet p true h)) =
      addressZero (addressed p h) (trueSet (a ∘ publicRankZero)) := by
  let assignment := a ∘ publicRankZero (n := p.n) (k := addressWidth p)
  obtain ⟨z,_,hm,hout⟩ :=
    programZero_sim assignment [] (zeroPins p.n (addressWidth p)) (.inr ()) (rowClause p h)
      [] [] (Extends.refl _) (model_nil assignment)
  rw [scheduledNet_zero]
  have he : evaluateSchedule a (numberSchedule publicRankZero (2*p.n+addressWidth p+1) (emittedZero p h)) =
      CNFTrace.read assignment z (emittedZero p h).1 :=
    evaluateSchedule_model publicRankZero publicRankZero_bound a _ _ _ hm
  rw [he]
  exact hout.read_b.trans (by
    simpa only [readBits_trueSet,assignment] using valueZero_source p h (trueSet assignment))

/-- Both existing positive graph decision theorems now take the identical
dense source instance used by the executable gate array. -/
theorem canonical_positive_decisions (s : SAT3) :
    let p := canonicalDense s
    (BoundedDerivative (truth (emitList p false).toFinset) 1
      (compile p false).threshold ↔ s.yes) ∧
    (BoundedDerivative (truth (emitList p true).toFinset) 0
      (compile p true).threshold ↔ s.yes) :=
  ⟨(emitList_one_iff _).trans (canonicalDense_yes s),
   (emitList_zero_iff _).trans (canonicalDense_yes s)⟩

/-- The executable increasing numbering uses exactly the same set of IDs
as the semantic dense reduction, independent of its chosen enumeration. -/
theorem canonicalDense_same_count (s : SAT3) : (canonicalDense s).n = s.dense.n := by
  have hset : (usedIDs s).toFinset = s.used := by
    ext i
    simp [usedIDs,SAT3.used,List.mem_mergeSort,List.mem_dedup]
  have hn : (usedIDs s).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)
  change (usedIDs s).length = s.used.card
  rw [← hset,List.toFinset_card_of_nodup hn]

theorem canonicalDense_same_sat (s : SAT3) : (canonicalDense s).yes ↔ s.dense.yes :=
  (canonicalDense_yes s).trans s.dense_yes.symm

end WidthPaper.Emitter
