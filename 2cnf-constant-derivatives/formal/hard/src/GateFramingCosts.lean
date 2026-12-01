import GateFramingBytes
namespace WidthPaper.FinalHard.RawTableau.Framing
open Paper7.WordSimulation WidthPaper.Emitter WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.Normalize WidthPaper.ReadTwo WidthPaper.ReductionComplete.StackWire
open RawTableau.GateFields RawTableau.AddressMachine
open Paper7.ReductionLanguages (Verifier PolyBound)
set_option autoImplicit false

/-- A single physical stack grows by at most one bit per charged step.
This ties the possibly large natural output offset to the very printer run. -/
theorem bank_growth {K : Nat} {B : Block K} {q s n z} (run : B.Exec q s n z)
    (j : Bank K) : (z j).length≤(s j).length+n := by
  induction run with
  | done _ => omega
  | @step q q' s op t z act next ih =>
    have h := (op j).length_apply_le (s j)
    change (z j).length≤((op j).apply (s j)).length+t at ih
    omega

theorem offset_le_fee (V : Verifier) (w : Nat) : specOffset V w≤5*(srcPort V).fee.eval w := by
  let S : Store 12 := fun i=> if i=5 then marks w else []
  obtain ⟨t,ht,r⟩ := offset_runs V w S (by simp [S]) (by simp [S])
  have h := bank_growth r (firstBanks 12 (srcPort V).scratch 2)
  simp [S] at h
  exact h.trans ht

theorem unitCost_poly {p : Nat→Nat} (hp : PolyBound p) : PolyBound (fun n=>unitCost (p n)) := by
  let k := PolyBound.constant
  exact (((k 18).mul hp).add ((k 16).mul (((k 8).mul ((hp.add (k 1)).pow 2)).add (k 2)))).add (k 40)

theorem headClock_mono {n N : Nat} (h : n≤N) : headClock n≤headClock N := by
  have := unitCost_mono (show 4*(n+1)+2 ≤ 4*(N+1)+2 by omega)
  unfold headClock; omega

theorem headClock_poly {p : Nat→Nat} (hp : PolyBound p) : PolyBound (fun n=>headClock (p n)) := by
  let k := PolyBound.constant
  let A := ((k 12).mul (((k 10).mul hp).add (k 3))).add (k 1)
  let B := ((k 5).mul (unitCost_poly (((k 4).mul (hp.add (k 1))).add (k 2)))).add (k 1)
  let C := ((k 3).mul (((k 6).mul hp).add (k 3))).add (k 4)
  exact (A.add B).add C

def framingCost (V : Verifier) (w m L : Nat) :=
  headClock (w+m+L) + 5*(srcPort V).fee.eval w +
  5*predPrinter.fee.eval (w+m+specOffset V w) + unitCost (addr w m m (specOffset V w)) +
  (L*(unitCost L+6)+1)

/-- One uniform polynomial in a common physical input-size bound covers all
four framing stages, including the cost of materializing the source-specific
output offset. No assumption that this offset was initially present. -/
theorem framingCost_poly (V : Verifier) : ∃ P : Nat→Nat, PolyBound P ∧
    ∀ N w m L, w≤N→m≤N→L≤N→framingCost V w m L≤P N := by
  obtain ⟨A,a,pfee⟩ := (srcPort V).fee.polynomial
  obtain ⟨B,b,gfee⟩ := predPrinter.fee.polynomial
  let k := PolyBound.constant
  let h := PolyBound.identity
  let offP := (k 5).mul ((k A).mul ((h.add (k 1)).pow a))
  let sum := ((k 2).mul h).add offP
  let addrP := (k 5).mul ((k B).mul ((sum.add (k 1)).pow b))
  let hh := headClock_poly ((k 3).mul h)
  let unit := unitCost_poly ((k 2).mul h)
  let pinsP := (h.mul ((unitCost_poly h).add (k 6))).add (k 1)
  refine ⟨_,(((hh.add offP).add addrP).add unit).add pinsP,?_⟩
  intro N w m L hw hm hL
  have fe : (srcPort V).fee.eval w ≤ A*(N+1)^a := (pfee w).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have off := offset_le_fee V w
  have aa : w+m+specOffset V w ≤ 2*N+5*(A*(N+1)^a) := by omega
  have ge : predPrinter.fee.eval (w+m+specOffset V w) ≤ B*((2*N+5*(A*(N+1)^a))+1)^b :=
    (gfee _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right aa 1) _))
  have he := headClock_mono (show w+m+L≤3*N by omega)
  have ue := unitCost_mono ((addr_le w m m (specOffset V w) (le_refl m)).trans (show w+m≤2*N by omega))
  have pe := Nat.mul_le_mul hL (Nat.add_le_add_right (unitCost_mono hL) 6)
  unfold framingCost
  change _≤headClock (3*N)+5*(A*(N+1)^a)+5*(B*((2*N+5*(A*(N+1)^a))+1)^b)+unitCost (2*N)+(N*(unitCost N+6)+1)
  omega

#print axioms framingCost_poly
end WidthPaper.FinalHard.RawTableau.Framing
