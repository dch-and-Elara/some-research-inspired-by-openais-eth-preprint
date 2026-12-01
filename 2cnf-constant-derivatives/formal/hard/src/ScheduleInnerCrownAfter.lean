import ScheduleBitCrownAfter

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges
open private WidthPaper.ReductionComplete.Normalize.endpointTapeBound from ScheduleBitRectAppend
open private WidthPaper.ReductionComplete.Normalize.rectStream_cons from ScheduleBitRectLoop

private abbrev tape := WidthPaper.ReductionComplete.Normalize.endpointWire

def innerCrownPairs (ms hs publicPart : List Nat) (bits : Nat) : List (List Nat × List Nat) :=
  (ms,publicPart)::bitRects ms hs (List.range bits)

def innerCrownAfter {d : Nat} (start bits markers helpers publicPart edges : Bank d) : Block (d+42+116) :=
  let l := firstBanks d 40
  let r := nextBanks d 40
  (liftBlock (firstBanks (d+42) 114) (appendRectEdges start markers publicPart edges)).seq
    (bitCrownAfter (l start) (l bits) (l markers) (l helpers) (r (nextBanks 26 12 8)))

def innerCrownBudget (M bits len : Nat) : Nat :=
  let U := bitRectangleBudget M len
  let L := U+2*bits*bitRectangleBudget M 0
  U+(2*rectLoopStepBudget M L+5)*bits+1+
    6*(M+M+U)+18*((2*M+1)*M)+20

set_option maxHeartbeats 2400000 in
/-- Write the initial public rectangle, then both orientations of
each bit rectangle, on one execution from resident endpoint tapes. -/
theorem innerCrownAfter_runs {d : Nat} (s : Store d)
    (start bits markers helpers publicPart edges : Bank d)
    (a n M : Nat) (ms hs ps : List Nat) (old : Word)
    (ha : s start = marks a) (hn : s bits = marks n)
    (hm : s markers = (tape ms).reverse) (hh : s helpers = (tape hs).reverse)
    (hp : s publicPart = (tape ps).reverse) (he : s edges = old)
    (size : a+3+6*n ≤ M) (nb : n ≤ M) (ml : ms.length ≤ M) (hl : hs.length ≤ M) (pl : ps.length ≤ M)
    (mv : ∀ x ∈ ms, x ≤ a) (hv : ∀ x ∈ hs, x ≤ a) (pv : ∀ x ∈ ps, x ≤ a) :
    ∃ t ≤ innerCrownBudget M n old.length, ∃ q : Store 40,
      (innerCrownAfter start bits markers helpers publicPart edges).Run
        (@twoStores (d+42) 114 (@twoStores d 40 s (fun _ => [])) (fun _ => [])) t
        (@twoStores (d+42) 114 (@twoStores d 40 s q)
          (rectLoopFrame (rectLoopStore 0 (a+3+6*n) n ms hs
            ((rectStream a (innerCrownPairs ms hs ps n)).reverse++old)))) := by
  let mid := (rectWire a (ms,ps)).reverse++old
  let U := bitRectangleBudget M old.length
  let L := U+2*n*bitRectangleBudget M 0
  let l := firstBanks d 40
  let r := nextBanks d 40
  let bank := r (nextBanks 26 12 8)
  obtain ⟨u,hu,q,A⟩ := appendRectEdges_runs s start markers publicPart edges
    a M ms ps old ha hm hp he (by omega) mv (fun v h => (pv v h).trans (by omega))
  let R := twoStores q (anchorStore [] (a+2) mid)
  let q₀ : Store (d+42) := @twoStores d 40 s R
  have h (j : Bank d) : q₀ (l j) = s j := twoStores_left _ _ _
  have tapeRead : q₀ bank = mid := (twoStores_right _ _ _).trans ((twoStores_right _ _ _).trans rfl)
  have gl := grow_on_bank A bank
  have empty : (@twoStores d 40 s (fun _ => [])) bank = [] := twoStores_right _ _ _
  change (q₀ bank).length ≤ ((@twoStores d 40 s (fun _ => [])) bank).length+u at gl
  rw [empty,tapeRead,List.length_nil,Nat.zero_add] at gl
  have T (xs : List Nat) (len : xs.length ≤ M) (fit : ∀ v ∈ xs, v ≤ a) :
      (tape xs).length ≤ (2*M+1)*M :=
    (WidthPaper.ReductionComplete.Normalize.endpointTapeBound xs M (fun v h => (fit v h).trans (by omega))).trans
      (Nat.mul_le_mul_left _ len)
  have m₁ := T ms ml mv
  have m₂ := T hs hl hv
  have m₃ := T ps pl pv
  have c₂ := Nat.mul_le_mul_left (29*M+31) ml
  have c₃ := Nat.mul_le_mul_left (29*M+31) pl
  change u ≤ 24*a+18*old.length+9*((tape ms).length+(tape ps).length)+34+
    13*((24*M+33)*2+1)+7*((29*M+31)*ms.length+1)+((29*M+31)*ps.length+1) at hu
  have uU : u ≤ U := by simp only [U,bitRectangleBudget]; omega
  obtain ⟨v,hv',B⟩ := bitCrownAfter_runs q₀ (l start) (l bits) (l markers) (l helpers)
    bank a n M L ms hs mid ((h _).trans ha) ((h _).trans hn) ((h _).trans hm) ((h _).trans hh)
    tapeRead size nb ml hl (fun x hx => (mv x hx).trans (by omega))
    (fun x hx => (hv x hx).trans (by omega)) (Nat.add_le_add_right (gl.trans uU) _)
  have ticks : ids 0 n = List.range n := by simp [ids]
  have word : (rectStream (a+3) (bitRects ms hs (ids 0 n))).reverse++mid =
      (rectStream a (innerCrownPairs ms hs ps n)).reverse++old := by
    rw [ticks,innerCrownPairs,WidthPaper.ReductionComplete.Normalize.rectStream_cons,List.reverse_append,List.append_assoc]
  rw [word] at B
  have run := Block.seq_run (lift_first_run (fun _ : Bank 114 => []) A) B
  change v ≤ (2*rectLoopStepBudget M L+5)*n+1+6*(a+n+mid.length)+
    9*((tape ms).length+(tape hs).length)+20 at hv'
  refine ⟨u+v,?_,R,run⟩
  change u+v ≤ U+(2*rectLoopStepBudget M L+5)*n+1+6*(M+M+U)+18*((2*M+1)*M)+20
  omega

#print axioms innerCrownAfter_runs

end WidthPaper.ReductionComplete.Normalize
