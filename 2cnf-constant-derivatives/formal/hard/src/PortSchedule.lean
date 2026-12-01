import SignedPorts

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

open CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift

variable {N T L s Δ : Nat} {old : List (Fin N × Fin N)}
variable (stride : 2 ≤ s) (fits : ∀ v, degree old v ≤ Δ) (size : L+1 = block s Δ)

/-- Intervals and edge hosts of the old path. The edge list is in host
order. No condition here speaks about the new path or its width. -/
structure OldHosts (old : List (Fin N × Fin N)) (T : Nat) where
  first : Fin N → Fin T
  last : Fin N → Fin T
  valid : ∀ v, first v ≤ last v
  host : Fin old.length → Fin T
  ordered : Monotone host
  left : ∀ i, first old[i].1 ≤ host i ∧ host i ≤ last old[i].1
  right : ∀ i, first old[i].2 ≤ host i ∧ host i ≤ last old[i].2
  noLoop : ∀ i : Fin old.length, old[i].1 ≠ old[i].2

private def Accepts (v : Fin N) (j : Fin (L+1)) (i : Nat) : Prop :=
  if h : i < old.length then ∃ a : Bool,
    let p := route old stride fits size ⟨i,h⟩ a
    p.1 = v ∧ j ≤ p.2
  else i = old.length

private instance acceptDecidable (v : Fin N) (j : Fin (L+1)) :
    DecidablePred (Accepts stride fits size v j) := by
  intro i
  unfold Accepts
  split <;> infer_instance

private theorem accepted_nonempty (v : Fin N) (j : Fin (L+1)) :
    ∃ i, Accepts stride fits size v j i :=
  ⟨old.length, by simp [Accepts]⟩

/-- Earliest edge visit which requires copy j. The sentinel triggers exit
traversal for all remaining copies. This is a finite executable search. -/
def deadline (v : Fin N) (j : Fin (L+1)) : Nat :=
  Nat.find (accepted_nonempty stride fits size v j)

private theorem deadline_spec (v : Fin N) (j : Fin (L+1)) :
    Accepts stride fits size v j (deadline stride fits size v j) :=
  Nat.find_spec _

theorem deadline_le (v : Fin N) (j : Fin (L+1)) :
    deadline stride fits size v j ≤ old.length :=
  Nat.find_min' _ (by simp [Accepts])

theorem deadline_monotone (v : Fin N) : Monotone (deadline stride fits size v) := by
  intro j k jk
  apply Nat.find_min'
  have accepted := deadline_spec stride fits size v k
  unfold Accepts at accepted ⊢
  split
  · rename_i h
    rw [dif_pos h] at accepted
    obtain ⟨a,first,last⟩ := accepted
    exact ⟨a,first,jk.trans last⟩
  · rename_i h
    rw [dif_neg h] at accepted
    exact accepted

variable (H : OldHosts old T)

private theorem port_host (i : Fin old.length) (a : Bool) :
    H.first (route old stride fits size i a).1 ≤ H.host i ∧
      H.host i ≤ H.last (route old stride fits size i a).1 := by
  cases a
  · exact H.left i
  · exact H.right i

/-- An individual port's own edge is its first eligible visit. This assertion
uses actual prefix ranks. -/
theorem deadline_at_route (i : Fin old.length) (a : Bool) :
    let p := route old stride fits size i a
    deadline stride fits size p.1 p.2 = i.val := by
  let p := route old stride fits size i a
  have le : deadline stride fits size p.1 p.2 ≤ i.val := by
    apply Nat.find_min'
    unfold Accepts
    rw [dif_pos i.isLt]
    exact ⟨a,rfl,le_rfl⟩
  apply le_antisymm le
  by_contra! lt
  let j : Fin old.length := ⟨deadline stride fits size p.1 p.2, lt.trans i.isLt⟩
  have hit := deadline_spec stride fits size p.1 p.2
  unfold Accepts at hit
  rw [dif_pos (lt.trans i.isLt)] at hit
  obtain ⟨b,same,hpos⟩ := hit
  have earlier : 2*j.val+b.toNat < 2*i.val+a.toNat := by
    dsimp [j]
    cases a <;> cases b <;> simp <;> omega
  have gap := ordered_gap old stride fits size j i b a earlier same
  change p.2.val ≤ (route old stride fits size j b).2.val at hpos
  change s-1 ≤ p.2.val-(route old stride fits size j b).2.val at gap
  omega

private def epoch (H : OldHosts old T) (v : Fin N) (i : Nat) : Nat :=
  if h : i < old.length then (H.host ⟨i,h⟩).val*(old.length+2)+(i+1)
  else (H.last v).val*(old.length+2)+(old.length+1)

/-- Slot of the host event, with slots zero and M+1 used for open and close. -/
def enterEpoch (v : Fin N) (j : Fin (L+1)) : Nat :=
  if j=0 then (H.first v).val*(old.length+2)
  else epoch H v (deadline stride fits size v j)

def closingEpoch (v : Fin N) : Nat :=
  (H.last v).val*(old.length+2)+(old.length+1)

private theorem epoch_between (v : Fin N) (j : Fin (L+1)) :
    (H.first v).val*(old.length+2) ≤ epoch H v (deadline stride fits size v j) ∧
      epoch H v (deadline stride fits size v j) ≤ closingEpoch H v := by
  let d := deadline stride fits size v j
  have hit : Accepts stride fits size v j d := deadline_spec stride fits size v j
  change (H.first v).val*(old.length+2) ≤ epoch H v d ∧
    epoch H v d ≤ (H.last v).val*(old.length+2)+(old.length+1)
  by_cases h : d < old.length
  · simp only [epoch,dif_pos h]
    rw [Accepts, dif_pos h] at hit
    obtain ⟨b, same,_⟩ := hit
    have host := port_host stride fits size H ⟨d,h⟩ b
    rw [same] at host
    have lo := Nat.mul_le_mul_right (old.length+2) host.1
    have hi := Nat.mul_le_mul_right (old.length+2) host.2
    omega
  · simp only [epoch,dif_neg h]
    have bound := Nat.mul_le_mul_right (old.length+2) (H.valid v)
    omega

theorem enterEpoch_between (v : Fin N) (j : Fin (L+1)) :
    (H.first v).val*(old.length+2) ≤ enterEpoch stride fits size H v j ∧
      enterEpoch stride fits size H v j ≤ closingEpoch H v := by
  unfold enterEpoch
  split
  · have h := Nat.mul_le_mul_right (old.length+2) (H.valid v)
    unfold closingEpoch
    omega
  · exact epoch_between stride fits size H v j

theorem enterEpoch_monotone (v : Fin N) :
    Monotone (enterEpoch stride fits size H v) := by
  intro j k jk
  by_cases hj : j=0
  · simpa [enterEpoch,hj] using (enterEpoch_between stride fits size H v k).1
  have hk : k≠0 := by
    intro eq
    subst k
    exact hj (le_antisymm jk (Fin.zero_le _))
  rw [enterEpoch,if_neg hj,enterEpoch,if_neg hk]
  let p := deadline stride fits size v j
  let q := deadline stride fits size v k
  have order : p ≤ q := deadline_monotone stride fits size v jk
  change epoch H v p ≤ epoch H v q
  by_cases hq : q < old.length
  · have hp : p < old.length := order.trans_lt hq
    rw [epoch,dif_pos hp,epoch,dif_pos hq]
    have ord : H.host ⟨p,hp⟩ ≤ H.host ⟨q,hq⟩ := H.ordered order
    have mul := Nat.mul_le_mul_right (old.length+2) ord
    omega
  · have h := (epoch_between stride fits size H v j).2
    have rhs : epoch H v q = closingEpoch H v := by simp [epoch,hq,closingEpoch]
    rwa [rhs]

def hostEpoch (i : Fin old.length) : Nat :=
  (H.host i).val*(old.length+2)+(i.val+1)

theorem port_by_host (i : Fin old.length) (a : Bool) :
    let p := route old stride fits size i a
    enterEpoch stride fits size H p.1 p.2 ≤ hostEpoch H i := by
  let p := route old stride fits size i a
  change enterEpoch stride fits size H p.1 p.2 ≤ hostEpoch H i
  unfold enterEpoch hostEpoch
  split
  · have lo := Nat.mul_le_mul_right (old.length+2) (port_host stride fits size H i a).1
    change (H.first p.1).val * (old.length+2) ≤ (H.host i).val * (old.length+2) at lo
    omega
  · rw [deadline_at_route stride fits size i a]
    unfold epoch
    rw [dif_pos i.isLt]

theorem host_by_close (i : Fin old.length) (a : Bool) :
    hostEpoch H i < closingEpoch H (route old stride fits size i a).1 := by
  have hi := i.isLt
  have bound := Nat.mul_le_mul_right (old.length+2) (port_host stride fits size H i a).2
  unfold hostEpoch closingEpoch
  omega

theorem later_copy_after_edge (i : Fin old.length) (a : Bool) (j : Fin (L+1))
    (higher : (route old stride fits size i a).2 < j) :
    hostEpoch H i < enterEpoch stride fits size H (route old stride fits size i a).1 j := by
  let p := route old stride fits size i a
  have jnz : j ≠ 0 := fun hj => (not_lt_of_ge (hj ▸ Fin.zero_le p.2)) higher
  unfold enterEpoch
  rw [if_neg jnz]
  let d := deadline stride fits size p.1 j
  change hostEpoch H i < epoch H p.1 d
  have distinct : i.val < d := by
    by_contra! di
    have h : d < old.length := di.trans_lt i.isLt
    let idx : Fin old.length := ⟨d,h⟩
    have hit := deadline_spec stride fits size p.1 j
    change Accepts stride fits size p.1 j d at hit
    rw [Accepts,dif_pos h] at hit
    obtain ⟨b,same,hj⟩ := hit
    by_cases eq : idx = i
    · have other : (route old stride fits size idx b).1 = (route old stride fits size idx a).1 :=
        same.trans (congrArg (fun i => (route old stride fits size i a).1) eq.symm)
      have ab : a = b := by
        have distinct := H.noLoop idx
        cases a <;> cases b <;> simp [route] at other ⊢ <;> tauto
      have pp : route old stride fits size idx b = p := by
        change route old stride fits size idx b = route old stride fits size i a
        rw [← ab, eq]
      rw [pp] at hj
      exact (not_lt_of_ge hj) higher
    · have dlt : d < i.val := lt_of_le_of_ne di (fun he => eq (Fin.ext he))
      have earlier : 2*idx.val+b.toNat < 2*i.val+a.toNat := by
        change 2*d+b.toNat < 2*i.val+a.toNat
        cases a <;> cases b <;> simp <;> omega
      have gap := ordered_gap old stride fits size idx i b a earlier same
      change s-1 ≤ p.2.val-(route old stride fits size idx b).2.val at gap
      change j.val ≤ (route old stride fits size idx b).2.val at hj
      change p.2.val < j.val at higher
      omega
  unfold epoch
  split
  · rename_i dh
    have h := H.ordered (show i ≤ (⟨d,dh⟩ : Fin old.length) from distinct.le)
    have mul := Nat.mul_le_mul_right (old.length+2) h
    change (H.host i).val*(old.length+2) ≤ (H.host ⟨d,dh⟩).val*(old.length+2) at mul
    unfold hostEpoch
    omega
  · exact host_by_close stride fits size H i a

#print axioms later_copy_after_edge
#print axioms deadline_at_route
#print axioms enterEpoch_between
#print axioms enterEpoch_monotone
end WidthPaper.SignedLift

