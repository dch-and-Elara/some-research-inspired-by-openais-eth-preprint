import AddressFromSource
import AddressLiteralSpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

def projectSourceLiteral (s : SAT3) (l : Literal s.n) : RankedLiteral :=
  (l.sign,(Emitter.usedIDs (CanonicalTrace.prune s)).idxOf l.index)

def emitterRows (s : SAT3) : List (List RankedLiteral) :=
  (CNFTrace.normalized (CanonicalTrace.source s)).map (List.map rankedProjection)

private theorem emitClause_proj (s : SAT3)
    (c : {c // c ∈ (CanonicalTrace.prune s).clauses}) :
    (Emitter.relabelClause (CanonicalTrace.prune s) c).map rankedProjection =
      c.val.map (projectSourceLiteral s) := by
  rw [Emitter.relabelClause,List.map_map]
  have funEq : rankedProjection ∘ Emitter.relabelLiteral (CanonicalTrace.prune s) c =
      projectSourceLiteral s ∘ Subtype.val := rfl
  rw [funEq]
  change c.val.attach.map (fun i => projectSourceLiteral s i.val) = _
  rw [List.attach_map_val]

private theorem no_new_taut (s : SAT3) (c : {c // c ∈ (CanonicalTrace.prune s).clauses})
    (h : CNFTrace.tautological c.val = false) :
    CNFTrace.tautological (Emitter.relabelClause (CanonicalTrace.prune s) c) = false := by
  by_contra ne
  have t : CNFTrace.tautological (Emitter.relabelClause (CanonicalTrace.prune s) c) = true :=
    by cases e : CNFTrace.tautological (Emitter.relabelClause (CanonicalTrace.prune s) c) <;> simp_all
  unfold CNFTrace.tautological at t
  obtain ⟨l,hl,hop⟩ := List.any_eq_true.mp t
  have hm := List.contains_iff_mem.mp hop
  obtain ⟨a,_,ha⟩ := List.mem_map.mp hl
  obtain ⟨b,_,hb⟩ := List.mem_map.mp hm
  have he := hb.trans (congrArg CNFTrace.opposite ha.symm)
  let p := CanonicalTrace.prune s
  have indices := congrArg Literal.index he
  change Emitter.denseIndex p b.val.index (Emitter.mem_usedIDs p c.property b.property) =
    Emitter.denseIndex p a.val.index (Emitter.mem_usedIDs p c.property a.property) at indices
  have eq := congrArg (fun k => (Emitter.usedIDs p).get k) indices
  simp only [Emitter.denseIndex_get] at eq
  have hs := congrArg Literal.sign he
  have e : b.val = CNFTrace.opposite a.val := by
    cases ha : a.val with
    | mk i sign =>
      cases hb : b.val with
      | mk j sig =>
        change b.val.sign = !a.val.sign at hs
        rw [ha,hb] at eq hs
        simp only at eq hs
        simp [CNFTrace.opposite,eq,hs]
  have yes : CNFTrace.tautological c.val = true :=
    List.any_eq_true.mpr ⟨a.val,a.property,List.contains_iff_mem.mpr (e ▸ b.property)⟩
  rw [h] at yes
  contradiction

private theorem rankedImage_normalized (s : SAT3) (raw : List (Literal s.n)) :
    canonicalLits (raw.map (projectSourceLiteral s)) =
      canonicalLits ((CNFTrace.normalizeClause raw).map (projectSourceLiteral s)) := by
  let lt : RankedLiteral → RankedLiteral → Prop := fun a b => rankedValue a < rankedValue b
  letI : IsAntisymm RankedLiteral lt := ⟨fun _ _ h k => (lt_asymm h k).elim⟩
  letI : IsIrrefl RankedLiteral lt := ⟨fun _ h => (lt_irrefl _ h)⟩
  apply List.Sorted.eq_of_mem_iff (r:=lt) (canonicalLits_sorted _) (canonicalLits_sorted _)
  intro l
  simp only [canonicalLits_mem,List.mem_map,CNFTrace.mem_normalizeClause]

/-- Before whole-table sorting, the locally normalized rows and the
canonical emitter's address rows have exactly the same row membership. -/
theorem emitterRows_mem (s : SAT3) (row : List RankedLiteral) :
    row ∈ (sourceRankRows s).map canonicalLits ↔ row ∈ emitterRows s := by
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    have hc' := List.mem_filter.mp hc
    have good : CNFTrace.tautological c = false := by
      cases h : CNFTrace.tautological c <;> simp_all
    let z := CNFTrace.normalizeClause c
    have zp : z ∈ (CanonicalTrace.prune s).clauses :=
      (CNFTrace.mem_normalized s z).mpr
        ⟨⟨c,hc'.1,rfl⟩,(tautological_normalize c).trans good⟩
    let d := Emitter.relabelClause (CanonicalTrace.prune s) ⟨z,zp⟩
    have dmem : d ∈ (CanonicalTrace.source s).clauses := by
      exact List.mem_map.mpr ⟨⟨z,zp⟩,List.mem_attach _ _,rfl⟩
    have g₀ := no_new_taut s ⟨z,zp⟩ ((tautological_normalize c).trans good)
    have g₁ := (tautological_normalize d).trans g₀
    have output : CNFTrace.normalizeClause d ∈ CNFTrace.normalized (CanonicalTrace.source s) :=
      (CNFTrace.mem_normalized _ _).mpr ⟨⟨d,dmem,rfl⟩,g₁⟩
    apply List.mem_map.mpr
    refine ⟨_,output,?_⟩
    rw [← canonicalLits_exact,show d.map rankedProjection = z.map (projectSourceLiteral s)
      from emitClause_proj s ⟨z,zp⟩]
    exact (rankedImage_normalized s c).symm
  · intro h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨d,hd,rfl⟩,_⟩ := (CNFTrace.mem_normalized _ _).mp hr
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hd
    obtain ⟨⟨c,hc,ec⟩,good⟩ := (CNFTrace.mem_normalized s z.val).mp z.property
    have good' : CNFTrace.tautological c = false := by
      rw [← tautological_normalize,ec,good]
    apply List.mem_map.mpr
    refine ⟨c.map (projectSourceLiteral s),List.mem_map.mpr
      ⟨c,List.mem_filter.mpr ⟨hc,by simp [good']⟩,rfl⟩,?_⟩
    rw [← canonicalLits_exact,emitClause_proj,rankedImage_normalized,ec]

#print axioms emitterRows_mem

end WidthPaper.ReductionComplete.Normalize

