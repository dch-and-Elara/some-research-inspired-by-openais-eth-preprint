import FlatRowOrder
import NumericRows

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

open private WidthPaper.Emitter.gatePins WidthPaper.Emitter.rows WidthPaper.Emitter.rowClauses
  from FunctionalEmitter in
set_option linter.unusedSimpArgs false in
private theorem actual_row_count {W : Type} [DecidableEq W] (f : W → Nat)
    (hf : Function.Injective f) (g : Gate W) (out : Nat) :
    (WidthPaper.Emitter.rowClauses (Emitter.numberGate f g) out).length = rowCount g := by
  cases g with
  | const | not =>
    simp [WidthPaper.Emitter.rowClauses,WidthPaper.Emitter.rows,WidthPaper.Emitter.gatePins,
      Emitter.numberGate,rowCount,List.eraseDups_cons]
  | and a b | xor a b =>
    by_cases h : a = b
    · subst b
      simp [WidthPaper.Emitter.rowClauses,WidthPaper.Emitter.rows,WidthPaper.Emitter.gatePins,
        Emitter.numberGate,rowCount,List.eraseDups_cons]
    · have he : f a ≠ f b := fun e => h (hf e)
      have he' : f b ≠ f a := Ne.symm he
      simp [WidthPaper.Emitter.rowClauses,WidthPaper.Emitter.rows,WidthPaper.Emitter.gatePins,
        Emitter.numberGate,rowCount,List.eraseDups_cons,h,he,he']

noncomputable def numberedClause {I : Type} [DecidableEq I] (c : Checked I) (rank : I → Nat)
    (m : Nat) (r : GateClauseIndex c.gates) : Finset (Nat × Bool) :=
  (gateCNF c.gates c.out r).image (fun l => (typedNumber rank m l.1,l.2))

open private WidthPaper.Emitter.rowClauses from FunctionalEmitter in
private theorem actual_gateRows {I : Type} [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ v, rank v < m)
    (j : Fin c.table.length) :
    let net := Emitter.numberSchedule rank m (c.result,c.table)
    let op := net.gates[j.val]'(by simp [net,Emitter.numberSchedule])
    (WidthPaper.Emitter.rowClauses op (m+j.val)).map List.toFinset =
      (typedGateRows c j).map (numberedClause c rank m) := by
  classical
  dsimp only
  have he := scheduled_checked_gate c rank m j
  have hi : Function.Injective (typedNumber rank m ∘ liftWire j) := by
    apply (typedNumber_injective rank m hr hm).comp
    intro a b h
    cases a <;> cases b <;> simp [liftWire,Fin.ext_iff] at h ⊢ <;> exact h
  have hk := actual_row_count (typedNumber rank m ∘ liftWire j) hi (c.gates j) (m+j.val)
  rw [← he] at hk
  apply List.ext_getElem?
  intro i
  by_cases h : i < rowCount (c.gates j)
  · let r := (rowRankEquiv (c.gates j)).symm ⟨i,h⟩
    have hi' : rowRank (c.gates j) r = i := by
      rw [← rowRankEquiv_val,Equiv.apply_symm_apply]
    have hactual := scheduled_numbered_row c rank m hr hm j r
    rw [List.getElem?_map,← hi']
    rw [hactual]
    rw [hi']
    have hfin : i < (List.finRange (rowCount (c.gates j))).length := by simpa only [List.length_finRange]
    simp only [typedGateRows,List.getElem?_map,List.getElem?_eq_getElem hfin,
      List.getElem_finRange,Option.map_some,numberedClause,gateCNF,r]
    rfl
  · rw [List.getElem?_eq_none (by simpa only [List.length_map,hk] using Nat.le_of_not_gt h)]
    symm
    apply List.getElem?_eq_none
    simpa [typedGateRows] using Nat.le_of_not_gt h

open private WidthPaper.Emitter.rowClauses from FunctionalEmitter in
/-- The flattened numerical CNF expression consumed by emitPositive,
including the final output pin. -/
def scheduledRawRows (net : Emitter.ScheduledNet) : Emitter.RawCNF :=
  (List.finRange net.gates.size).flatMap
    (fun i => WidthPaper.Emitter.rowClauses net.gates[i.val] (net.inputs+i.val)) ++ [[(net.output,true)]]

private theorem flatMap_finRange_congr {B : Type} {x y : Nat}
    {f : Fin x → List B} {g : Fin y → List B}
    (h : x = y) (hh : ∀ i j, i.val = j.val → f i = g j) :
    (List.finRange x).flatMap f = (List.finRange y).flatMap g := by
  subst y
  apply congrArg (fun p => (List.finRange x).flatMap p)
  funext z
  exact hh z z rfl

/-- The **whole** flat row list is in canonical physical order, including
signs and the final pin. Converting each clause to a finset exposes its
membership without imposing a literal list order. -/
theorem scheduled_raw_rows {I : Type} [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ v, rank v < m) :
    (scheduledRawRows (Emitter.numberSchedule rank m (c.result,c.table))).map List.toFinset =
      (typedRowList c).map (numberedClause c rank m) := by
  classical
  unfold scheduledRawRows typedRowList
  rw [List.map_append,List.map_append,List.map_flatMap,List.map_flatMap]
  congr 1
  · apply flatMap_finRange_congr
    · simp [Emitter.numberSchedule]
    · intro i j hij
      simpa only [hij] using actual_gateRows c rank m hr hm j
  · simp [numberedClause,gateCNF,scheduled_checked_output]

#print axioms scheduled_raw_rows

end WidthPaper.FinalEmitter
