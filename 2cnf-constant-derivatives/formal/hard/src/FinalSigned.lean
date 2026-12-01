import FieldTransfer

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CopyParity CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift

section OldPath

variable {N T : Nat} (es : List (Fin N × Fin N))
variable (bags : Fin T → Finset (Fin N))
variable (cover : TwoCNFWidth.Covers (fun u v => (u,v) ∈ es) bags)
variable (loopless : ∀ (e : Fin N × Fin N), e ∈ es → e.1 ≠ e.2)
variable (nonempty : es ≠ [])

/-- Executable enumeration, from actual old bags through the sorted host
schedule to the literal signed clauses and compact copy snapshots. -/
def emitSignedFromBags (g K : Nat) (zero : Bool) : PathInstance :=
  emitCompactFields g (ordered_nonempty es bags cover nonempty)
    (hostsFromOldBags es bags cover loopless) K zero

/-- Finite reduction on the same object that the costed serializer consumes.
There are no supplied signed witnesses or signed layout conditions. -/
theorem emitSignedFromBags_exact (g : Nat) (hg : 3 ≤ g) (K q : Nat) (zero : Bool)
    (width : ∀ t, (bags t).card ≤ q) :
    let x := emitSignedFromBags es bags cover loopless nonempty g K zero
    let B := fixedStride g * maxDegree (ordered es bags cover)
    x.ValidPath ∧ x.UnitFree ∧ x.Bipartite ∧ x.ReadAtMost 3 ∧ x.width ≤ 2*q ∧
    (∀ i, (polarityIds false x.clauses).count i=1 ∧ (polarityIds true x.clauses).count i≤2) ∧
    numericGirth x g ∧
    x.budget = (if zero then B*K else N*B-N+K) ∧
    x.clauses.length = es.length+N*B ∧ x.bags.length ≤ N*B+N+es.length ∧
    (x.yes (if zero then 0 else 1) ↔
      FormulaYes (es.map (fun (u,v) => positiveClause u v)) K (if zero then 0 else 1)) ∧
    (∃ steps ≤ 6*x.word.length+2,
      (Program.primitive Emitter.serializer).Runs (Emitter.pathWire x) steps x.word) := by
  let old := ordered es bags cover
  let hn := ordered_nonempty es bags cover nonempty
  let H := hostsFromOldBags es bags cover loopless
  let x := emitSignedFromBags es bags cover loopless nonempty g K zero
  let y := signedFromBags es bags cover loopless nonempty g K zero
  have ⟨budget,clauses,bagsSame⟩ := emitCompactFields_refines g hn H K zero
  obtain ⟨path',unit',bip',read',width',signs',girth',sem'⟩ :=
    compact_field_transfer budget clauses bagsSame g
  obtain ⟨yp,yu,yb,yr,yw,ys,yg,yk,yy,_⟩ :=
    signedFromBags_exact es bags cover loopless nonempty g hg K q zero width
  obtain ⟨_,_,_,_,_,_,_,_,lenC,lenB,_,_,_⟩ :=
    signedCompactPath_exact g hn H hg K q zero
      (fun t => by rw [computed_old_bag es bags cover loopless]; exact width t)
  have blocks : cycleLast g (ordered es bags cover)+1 =
      fixedStride g * maxDegree (ordered es bags cover) := fixed_block g hn
  have oldLen := (ordered_perm es bags cover).length_eq
  rw [blocks,oldLen] at lenC lenB
  refine ⟨path' yp,unit' yu,bip' yb,read' yr,?_,?_,girth' yg,budget.trans yk,
    clauses.length_eq.trans lenC, bagsSame.length_eq.le.trans lenB,
    (sem' _).trans yy,Emitter.path_serializer x⟩
  · exact width'.le.trans yw
  · intro i
    exact ⟨(signs' false i).trans (ys i).1, (signs' true i).le.trans (ys i).2⟩

end OldPath

section CanonicalSAT

variable (s : SAT3) (zero : Bool)
local notation "S0" => (CanonicalTrace.source s)
local notation "Old" => (CNFTrace.emitList S0 zero)
local notation "V0" => (EmittedVertices S0 zero)
local notation "K0" => ((CNFTrace.compile S0 zero).threshold)

/-- Both targets of the canonically normalized SAT word reduce to the
actual executable fields of one signed, bipartite large-girth instance. -/
theorem emitted_signed_canonical_sat {T : Nat} (bags : Fin T → Finset V0)
    (cover : TwoCNFWidth.Covers (fun u v => (u,v) ∈ Old) bags)
    (nonempty : Old ≠ []) (g : Nat) (hg : 3 ≤ g) (q : Nat) (width : ∀ t, (bags t).card ≤ q) :
    let x := emitSignedFromBags Old bags cover (emitted_loopless s zero) nonempty g K0 zero
    x.ValidPath ∧ x.UnitFree ∧ x.Bipartite ∧ x.ReadAtMost 3 ∧ x.width ≤ 2*q ∧
    (∀ i, (polarityIds false x.clauses).count i=1 ∧ (polarityIds true x.clauses).count i≤2) ∧
    numericGirth x g ∧ (x.yes (if zero then 0 else 1) ↔ SAT3Language s.word) ∧
    (∃ steps ≤ 6*x.word.length+2,
      (Program.primitive Emitter.serializer).Runs (Emitter.pathWire x) steps x.word) := by
  obtain ⟨vp,un,bi,read,wd,sign,girth,_,_,_,sem,run⟩ :=
    emitSignedFromBags_exact Old bags cover (emitted_loopless s zero) nonempty g hg K0 q zero width
  have orig := CanonicalTrace.positive s zero []
  rw [tracePositive,formulaInstance_yes] at orig
  refine ⟨vp,un,bi,read,wd,sign,girth,sem.trans ?_,run⟩
  simpa [originalClauses,clausePorts,List.map_map,Function.comp_def] using orig

end CanonicalSAT

#print axioms emitSignedFromBags
#print axioms emitSignedFromBags_exact
#print axioms emitted_signed_canonical_sat
end WidthPaper.SignedLift

