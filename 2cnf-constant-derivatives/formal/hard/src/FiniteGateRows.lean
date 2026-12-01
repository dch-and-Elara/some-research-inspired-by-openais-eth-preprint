import FlatNumericRows

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

private theorem typedNumber_bound {I : Type} {m g : Nat} (rank : I → Nat)
    (h : ∀ i, rank i < m) (w : I ⊕ Fin g) : typedNumber rank m w < m+g := by
  cases w with
  | inl i => exact (h i).trans_le (Nat.le_add_right ..)
  | inr j => exact Nat.add_lt_add_left j.isLt m

theorem raw_rows_valid {I : Type} [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ v, rank v < m) :
    ∀ rs ∈ scheduledRawRows (Emitter.numberSchedule rank m (c.result,c.table)),
      ∀ l ∈ rs, l.1 < m+c.table.length := by
  intro rs hrs l hl
  have h : rs.toFinset ∈ (scheduledRawRows (Emitter.numberSchedule rank m (c.result,c.table))).map
      List.toFinset := List.mem_map.mpr ⟨rs,hrs,rfl⟩
  rw [scheduled_raw_rows c rank m hr hm] at h
  obtain ⟨r,_,he⟩ := List.mem_map.mp h
  have h' : l ∈ numberedClause c rank m r := he ▸ List.mem_toFinset.mpr hl
  obtain ⟨x,_,rfl⟩ := mem_image.mp h'
  exact typedNumber_bound rank hm x.1

open private WidthPaper.Emitter.finiteLiteral from FunctionalEmitter in
private theorem finite_clause_of_bounds (w : Nat) (rs : List (Nat × Bool))
    (h : ∀ l ∈ rs, l.1 < w) :
    ∃ xs : List (WidthPaper.Literal w),
      rs.mapM (WidthPaper.Emitter.finiteLiteral w) = some xs ∧
      xs.map Emitter.rawLiteral = rs := by
  induction rs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons l rs ih =>
    have hl := h l (List.mem_cons_self ..)
    obtain ⟨xs,hxs,hs⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨⟨⟨l.1,hl⟩,l.2⟩::xs,?_,?_⟩
    · simp [List.mapM_cons,WidthPaper.Emitter.finiteLiteral,hl,hxs]
    · simp [Emitter.rawLiteral,hs]

open private WidthPaper.Emitter.finiteGraph WidthPaper.Emitter.finiteLiteral from FunctionalEmitter in
private theorem finite_graph_of_bounds (w : Nat) (f : Emitter.RawCNF)
    (h : ∀ rs ∈ f, ∀ l ∈ rs, l.1 < w) :
    ∃ F : Emitter.WireCNF w, WidthPaper.Emitter.finiteGraph w f = some F ∧
      F.map (List.map Emitter.rawLiteral) = f := by
  induction f with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons rs f ih =>
    obtain ⟨xs,hxs,hs⟩ := finite_clause_of_bounds w rs (h rs (List.mem_cons_self ..))
    obtain ⟨F,hF,hF'⟩ := ih (fun rr hrr => h rr (List.mem_cons_of_mem _ hrr))
    refine ⟨xs::F,?_,?_⟩
    · simp [WidthPaper.Emitter.finiteGraph,List.mapM_cons,hxs,
        show f.mapM (List.mapM (WidthPaper.Emitter.finiteLiteral w)) = some F from hF]
    · simp [hs,hF']

open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter in
/-- The actual guarded bound conversion of the full flattened gate CNF
succeeds and preserves every typed clause under the common numbering. -/
theorem actual_finite_gateCNF {I : Type} [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ v, rank v < m) :
    let net := Emitter.numberSchedule rank m (c.result,c.table)
    ∃ F : Emitter.WireCNF (m+c.table.length),
      WidthPaper.Emitter.finiteGraph (m+c.table.length) (scheduledRawRows net) = some F ∧
      F.map (fun lits => (lits.map Emitter.rawLiteral).toFinset) =
        (typedRowList c).map (numberedClause c rank m) := by
  obtain ⟨F,hF,he⟩ := finite_graph_of_bounds _ _ (raw_rows_valid c rank m hr hm)
  refine ⟨F,hF,?_⟩
  rw [← scheduled_raw_rows c rank m hr hm,← he,List.map_map]
  rfl

#print axioms raw_rows_valid
#print axioms actual_finite_gateCNF

end WidthPaper.FinalEmitter
