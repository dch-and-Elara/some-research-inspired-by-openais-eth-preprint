import HostedInput
import ScheduledCompact
import NumberedPromises
import CanonicalTraceIntegration

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CopyParity CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift

theorem formula_yes_perm {V : Type} [Fintype V] {F G : Formula V}
    (h : F.Perm G) (K : Nat) (target : Bit) :
    FormulaYes F K target ↔ FormulaYes G K target := by
  classical
  have equal : indicator F = indicator G := by
    funext a
    have sat : Satisfies F a ↔ Satisfies G a :=
      ⟨fun hw c hc => hw c (h.mem_iff.mpr hc), fun hw c hc => hw c (h.mem_iff.mp hc)⟩
    simp only [indicator,sat]
  unfold FormulaYes
  rw [equal]

section SuppliedPath
variable {N T : Nat} (es : List (Fin N × Fin N))
variable (bags : Fin T → Finset (Fin N))
variable (cover : TwoCNFWidth.Covers (fun u v => (u,v) ∈ es) bags)
variable (loopless : ∀ (e : Fin N × Fin N), e ∈ es → e.1 ≠ e.2)
variable (nonempty : es ≠ [])

include nonempty in
theorem ordered_nonempty : ordered es bags cover ≠ [] := by
  intro nil
  have h := (ordered_perm es bags cover).length_eq
  rw [nil] at h
  exact nonempty (List.length_eq_zero_iff.mp h.symm)

noncomputable def signedFromBags (g K : Nat) (zero : Bool) : PathInstance :=
  signedCompactPath g (ordered_nonempty es bags cover nonempty)
    (hostsFromOldBags es bags cover loopless) K zero

/-- An old path certificate suffices to produce one new signed instance.
All the promises, decision, and serializer refer to that instance. -/
theorem signedFromBags_exact (g : Nat) (hg : 3 ≤ g) (K q : Nat) (zero : Bool)
    (width : ∀ t, (bags t).card ≤ q) :
    let x := signedFromBags es bags cover loopless nonempty g K zero
    let B := fixedStride g * maxDegree (ordered es bags cover)
    x.ValidPath ∧ x.UnitFree ∧ x.Bipartite ∧ x.ReadAtMost 3 ∧ x.width ≤ 2*q ∧
    (∀ i, (polarityIds false x.clauses).count i=1 ∧ (polarityIds true x.clauses).count i≤2) ∧
    numericGirth x g ∧
    x.budget = (if zero then B*K else N*B-N+K) ∧
    (x.yes (if zero then 0 else 1) ↔
      FormulaYes (es.map (fun (u,v) => positiveClause u v)) K (if zero then 0 else 1)) ∧
    (∃ steps ≤ 6*x.word.length+2,
      (Program.primitive Emitter.serializer).Runs (Emitter.pathWire x) steps x.word) := by
  let old := ordered es bags cover
  let hn := ordered_nonempty es bags cover nonempty
  let H := hostsFromOldBags es bags cover loopless
  let x := signedFromBags es bags cover loopless nonempty g K zero
  let L := cycleLast g old
  let ports := routes old (fixedStride_min g) (degree_le_max old) (fixed_block g hn)
  let timed := timedWalk (fixedStride_min g) (degree_le_max old) (fixed_block g hn) H
  let edge := edgeTick (L:=L) (s:=fixedStride g) (Δ:=maxDegree old) H
  let w := compactWalk timed edge
  let F := portCycleFormula ports
  obtain ⟨valid,unit,bip,wd,counts,girth,budget,_,_,_,sem,_,_⟩ :=
    signedCompactPath_exact g hn H hg K q zero
      (fun t => by rw [computed_old_bag es bags cover loopless]; exact width t)
  have read := numbered_read_three (numbering N L) F x.budget (walkBags w) counts
  have gg := numbered_girth (numbering N L) F x.budget (walkBags w) g girth
  have hb : cycleLast g (ordered es bags cover)+1 = fixedStride g * maxDegree (ordered es bags cover) :=
    fixed_block g hn
  have budget' : x.budget =
      (if zero then fixedStride g*maxDegree old*K else N*(fixedStride g*maxDegree old)-N+K) := by
    rw [hb] at budget
    exact budget
  refine ⟨valid,unit,bip,read.1,wd,read.2,gg,budget',sem.trans ?_,Emitter.path_serializer x⟩
  exact formula_yes_perm ((ordered_perm es bags cover).map (fun (u,v) => positiveClause u v)) K _

end SuppliedPath

section CanonicalSAT

variable (s : SAT3) (zero : Bool)
local notation "Source" => (CanonicalTrace.source s)
local notation "Edges" => (CNFTrace.emitList Source zero)
local notation "V" => (EmittedVertices Source zero)
local notation "K" => ((CNFTrace.compile Source zero).threshold)

theorem emitted_loopless : ∀ e ∈ Edges, (e : V × V).1 ≠ e.2 :=
  fun e he => CNFTrace.emitList_distinct Source zero e (List.mem_toFinset.mpr he)

/-- Connect to the canonical, numbered SAT source for both values of the
target flag. Old bags must cover the canonical positive graph. -/
theorem canonical_signed_from_bags {T : Nat} (bags : Fin T → Finset V)
    (cover : TwoCNFWidth.Covers (fun u v => (u,v) ∈ Edges) bags)
    (nonempty : Edges ≠ []) (g : Nat) (hg : 3 ≤ g) (q : Nat) (width : ∀ t, (bags t).card ≤ q) :
    let x := signedFromBags Edges bags cover (emitted_loopless s zero) nonempty g K zero
    x.ValidPath ∧ x.UnitFree ∧ x.Bipartite ∧ x.ReadAtMost 3 ∧ x.width ≤ 2*q ∧
    (∀ i, (polarityIds false x.clauses).count i=1 ∧ (polarityIds true x.clauses).count i≤2) ∧
    numericGirth x g ∧
    (x.yes (if zero then 0 else 1) ↔ SAT3Language s.word) ∧
    (∃ steps ≤ 6*x.word.length+2,
      (Program.primitive Emitter.serializer).Runs (Emitter.pathWire x) steps x.word) := by
  obtain ⟨valid,unit,bip,read,wd,pol,gr,_,sem,run⟩ :=
    signedFromBags_exact Edges bags cover (emitted_loopless s zero) nonempty g hg K q zero width
  have pos := CanonicalTrace.positive s zero []
  rw [tracePositive,formulaInstance_yes] at pos
  have orig : FormulaYes ((Edges).map (fun (u,v) => positiveClause u v)) K (if zero then 0 else 1)
      ↔ SAT3Language s.word := by
    simpa [originalClauses,clausePorts,List.map_map,Function.comp_def] using pos
  exact ⟨valid,unit,bip,read,wd,pol,gr,sem.trans orig,run⟩

end CanonicalSAT

#print axioms signedFromBags_exact
#print axioms canonical_signed_from_bags
end WidthPaper.SignedLift


