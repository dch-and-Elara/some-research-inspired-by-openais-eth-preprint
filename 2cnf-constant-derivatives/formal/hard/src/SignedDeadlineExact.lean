import SignedDeadlineScan
import SignedClauseExact

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open SignedLift CopyParity CopyParity.CNF

open private WidthPaper.SignedLift.Accepts WidthPaper.SignedLift.deadline_spec
  WidthPaper.SignedLift.accepted_nonempty from PortSchedule

def matchingPairs (E : List EdgeIds) (B S : Nat) : List EdgeIds :=
  List.ofFn fun j : Fin E.length => matchingPair E j B S

theorem matchingRows_as_positive (E : List EdgeIds) (B S : Nat) :
    matchingRows E B S = positiveRows (matchingPairs E B S) := by
  simp [matchingRows,matchingPairs,positiveRows,List.map_ofFn,Function.comp_def]

theorem withinSlots_iff (lo hi u : Nat) : withinSlots lo hi u = true ↔ lo ≤ u ∧ u < hi := by
  simp [withinSlots,Bool.and_eq_true]

/-- Without dividing physical numeric IDs, a half-open interval filters
exactly the ports in the correct group at or beyond its current copy. -/
theorem copyWindow_exact {N L : Nat} (v : Fin N) (j : Fin (L+1))
    (port : CycleCopy (Fin N) L) :
    withinSlots (v.val*(L+1)+j.val) ((v.val+1)*(L+1)) (numbering N L port).val = true ↔
      port.1 = v ∧ j ≤ port.2 := by
  rw [withinSlots_iff,numbered_value]
  let B := L+1
  let u := port.1.val
  let k := port.2.val
  have klt : k < B := port.2.isLt
  have jlt : j.val < B := j.isLt
  change v.val*B+j.val ≤ u*B+k ∧ u*B+k < (v.val+1)*B ↔
    port.1 = v ∧ j ≤ port.2
  constructor
  · rintro ⟨left,right⟩
    have equ : u = v.val := by
      rcases lt_trichotomy u v.val with h | h | h
      · have h₁ := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at h₁
        omega
      · exact h
      · have h₂ := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
        exact (Nat.not_le_of_lt right (h₂.trans (Nat.le_add_right _ _))).elim
    refine ⟨Fin.ext equ,?_⟩
    change j.val ≤ k
    rw [equ] at left
    omega
  · rintro ⟨e,h⟩
    have eq : u = v.val := congrArg Fin.val e
    have h' : j.val ≤ k := h
    rw [eq,Nat.add_mul,Nat.one_mul]
    omega

theorem matchingPair_exact {N L S Δ : Nat} (E : List (Fin N × Fin N))
    (w : 2 ≤ S) (fits : ∀ v, degree E v ≤ Δ) (size : L+1 = block S Δ) (i : Fin E.length) :
    let k : Fin (E.map bareEdgeIds).length := ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
    matchingPair (E.map bareEdgeIds) k (L+1) S =
      ((numbering N L (route E w fits size i false)).val,(numbering N L (route E w fits size i true)).val) := by
  dsimp only
  unfold matchingPair
  rw [rankAt_bare E i false,rankAt_bare E i true,numbered_value,numbered_value]
  simp [route,List.getElem_map,bareEdgeIds,Nat.add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
/-- Numerical interval scanning obtains the exact manuscript port deadline,
including the true group-exit sentinel on a query with no remaining port. -/
theorem firstRoute_eq_deadline {N L S Δ : Nat} (E : List (Fin N × Fin N))
    (w : 2 ≤ S) (fits : ∀ v, degree E v ≤ Δ) (size : L+1 = block S Δ)
    (v : Fin N) (j : Fin (L+1)) :
    firstRoute (v.val*(L+1)+j.val) ((v.val+1)*(L+1))
      (matchingPairs (E.map bareEdgeIds) (L+1) S) = deadline w fits size v j := by
  let lo := v.val*(L+1)+j.val
  let hi := (v.val+1)*(L+1)
  let P := matchingPairs (E.map bareEdgeIds) (L+1) S
  let d := firstRoute lo hi P
  have pl : P.length = E.length := by simp [P,matchingPairs]
  have dh : d ≤ E.length := (firstRoute_le lo hi P).trans (le_of_eq pl)
  have accept (i : Nat) (e : i<E.length) :
      routeHit lo hi (P[i]'(pl.symm ▸ e)) = true ↔
        WidthPaper.SignedLift.Accepts w fits size v j i := by
    have pos : P[i]'(pl.symm ▸ e) =
        ((numbering N L (route E w fits size ⟨i,e⟩ false)).val,
          (numbering N L (route E w fits size ⟨i,e⟩ true)).val) := by
      dsimp only [P,matchingPairs]
      rw [List.getElem_ofFn]
      exact matchingPair_exact E w fits size ⟨i,e⟩
    rw [pos,routeHit,Bool.or_eq_true,copyWindow_exact,copyWindow_exact,
      WidthPaper.SignedLift.Accepts,dif_pos e]
    constructor
    · rintro (sig | sig)
      · exact ⟨false,sig⟩
      · exact ⟨true,sig⟩
    · rintro ⟨a,sig⟩
      cases a
      · exact Or.inl sig
      · exact Or.inr sig
  have good : WidthPaper.SignedLift.Accepts w fits size v j d := by
    by_cases h : d<E.length
    · apply (accept d h).mp
      exact (firstRoute_spec lo hi P).2 (pl.symm ▸ h)
    · have eq : d=E.length := by omega
      simp [WidthPaper.SignedLift.Accepts,eq]
  have left : deadline w fits size v j ≤ d :=
    Nat.find_min' (WidthPaper.SignedLift.accepted_nonempty w fits size v j) good
  apply le_antisymm _ left
  by_contra! h
  have fitD : deadline w fits size v j < E.length := h.trans_le dh
  have valid := WidthPaper.SignedLift.deadline_spec w fits size v j
  have yes := (accept _ fitD).mpr valid
  rw [(firstRoute_spec lo hi P).1 _ h (pl.symm ▸ fitD)] at yes
  contradiction

#print axioms matchingRows_as_positive
#print axioms firstRoute_eq_deadline

end WidthPaper.ReductionComplete.Normalize

