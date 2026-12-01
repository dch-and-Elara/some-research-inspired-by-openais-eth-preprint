import SignedSAT

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CopyParity CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift
variable {N L T : Nat}

/-- Deterministic clause enumeration using the actual consecutive number
order of the original variables. -/
def explicitClauses (ports : List (PortEdge (Fin N) L)) : Formula (CycleCopy (Fin N) L) :=
  portClauses ports ++ (List.finRange N).flatMap groupCycle

theorem explicitClauses_perm (ports : List (PortEdge (Fin N) L)) :
    (explicitClauses ports).Perm (portCycleFormula ports) := by
  unfold explicitClauses portCycleFormula cycleClauses
  apply List.Perm.append_left
  apply List.Perm.flatMap_right
  apply (List.perm_ext_iff_of_nodup (List.nodup_finRange N)
    (Finset.nodup_toList (Finset.univ : Finset (Fin N)))).mpr
  simp

/-- An actual list producer for one bag. Its order is by copy ID. -/
def explicitBag (W : Walk (Fin N) L T) (t : Fin T) : List (CycleCopy (Fin N) L) :=
  ((List.finRange (N*(L+1))).map (numbering N L).symm).filter (fun x =>
    decide (W.enter x.1 x.2 ≤ t ∧ t ≤ stop W x.1 x.2))

theorem explicitBag_perm (W : Walk (Fin N) L T) (t : Fin T) :
    (explicitBag W t).Perm (copyBags W t).toList := by
  classical
  have nd : (explicitBag W t).Nodup :=
    ((List.nodup_finRange _).map (numbering N L).symm.injective).filter _
  apply (List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).mpr
  simp [explicitBag,Alive]
  intro a _ _
  exact ⟨numbering N L a,(numbering N L).symm_apply_apply a⟩

/-- A computable presentation of the compact certificate fields. -/
def emitCompactFields {old : List (Fin N × Fin N)}
    (g : Nat) (nonempty : old ≠ []) (H : OldHosts old T) (K : Nat) (zero : Bool) :
    PathInstance :=
  let L := cycleLast g old
  let stride := fixedStride_min g
  let fit := degree_le_max old
  let size := fixed_block g nonempty
  let ports := routes old stride fit size
  let W := compactWalk (timedWalk stride fit size H)
    (edgeTick (L:=L) (s:=fixedStride g) (Δ:=maxDegree old) H)
  formulaInstance (numbering N L) (explicitClauses ports)
    (if zero then (L+1)*K else N*(L+1)-N+K)
    (List.ofFn (explicitBag W))

/-- The executable fields contain the same clauses, the same budget and the
same vertices in each corresponding bag as the certified compact path. -/
theorem emitCompactFields_refines {old : List (Fin N × Fin N)}
    (g : Nat) (nonempty : old ≠ []) (H : OldHosts old T) (K : Nat) (zero : Bool) :
    let x := emitCompactFields g nonempty H K zero
    let y := signedCompactPath g nonempty H K zero
    x.budget=y.budget ∧
      List.Perm x.clauses y.clauses ∧ List.Forall₂ List.Perm x.bags y.bags := by
  let L := cycleLast g old
  let ports := routes old (fixedStride_min g) (degree_le_max old) (fixed_block g nonempty)
  let W := compactWalk (timedWalk (fixedStride_min g) (degree_le_max old) (fixed_block g nonempty) H)
    (edgeTick (L:=L) (s:=fixedStride g) (Δ:=maxDegree old) H)
  refine ⟨?_,?_,?_⟩
  · simp [emitCompactFields,signedCompactPath,path,signedInstance,formulaInstance]
  · exact (explicitClauses_perm ports).map _
  · change List.Forall₂ List.Perm
      ((List.ofFn (explicitBag W)).map (List.map (numbering N L)))
      ((List.ofFn (fun t => (copyBags W t).toList)).map (List.map (numbering N L)))
    simp only [List.map_ofFn,Function.comp_def]
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro i hi hj
    simpa only [List.get_eq_getElem,List.getElem_ofFn] using
      (explicitBag_perm W ⟨i,by simpa only [List.length_ofFn] using hi⟩).map (numbering N L)

theorem emitCompactFields_serializer {old : List (Fin N × Fin N)}
    (g : Nat) (nonempty : old ≠ []) (H : OldHosts old T) (K : Nat) (zero : Bool) :
    let x := emitCompactFields g nonempty H K zero
    ∃ steps ≤ 6*x.word.length+2,
      (Program.primitive Emitter.serializer).Runs (Emitter.pathWire x) steps x.word :=
  Emitter.path_serializer _

#print axioms emitCompactFields
#print axioms emitCompactFields_refines
#print axioms emitCompactFields_serializer
end WidthPaper.SignedLift
