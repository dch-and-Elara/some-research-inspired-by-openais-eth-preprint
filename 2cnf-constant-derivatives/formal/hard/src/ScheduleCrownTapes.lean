import ScheduleCrownEndpointLoad
import ScheduleHelperMaterialize
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev tape := WidthPaper.ReductionComplete.Normalize.endpointWire

structure CrownTapeBanks (d : Nat) where
  publicInputs : Bank d
  padded : Bank d
  firstPayload : Bank d
  markersStart : Bank d
  markersCount : Bank d

abbrev crownTapeWork (d : Nat) := d+14+14+14+14

private def crownTapeFirst {d : Nat} (b : CrownTapeBanks d) : Block (d+14+14) :=
  let l := firstBanks d 12
  (liftBlock (firstBanks (d+14) 12) (consecutiveEndpointsAfter b.markersStart b.markersCount none)).seq
    (helperEndpointsAfter (l b.publicInputs) (l b.padded))

def crownTapesAfter {d : Nat} (b : CrownTapeBanks d) : Block (crownTapeWork d) :=
  let l := firstBanks (d+14) 12 ∘ firstBanks d 12
  (liftBlock (firstBanks (d+14+14) 26) (crownTapeFirst b)).seq
    (publicPayloadEndpointsAfter (l b.publicInputs) (l b.padded) (l b.firstPayload))

def crownTapeOriginal {d : Nat} (j : Bank d) : Bank (crownTapeWork d) :=
  firstBanks (d+14+14) 26 (firstBanks (d+14) 12 (firstBanks d 12 j))

def crownMarkerTape (d : Nat) : Bank (crownTapeWork d) :=
  firstBanks (d+14+14) 26 (firstBanks (d+14) 12 (nextBanks d 12 8))

def crownHelperTape (d : Nat) : Bank (crownTapeWork d) :=
  firstBanks (d+14+14) 26 (nextBanks (d+14) 12 8)

def crownPublicTape (d : Nat) : Bank (crownTapeWork d) :=
  nextBanks (d+14+14) 26 (nextBanks 12 12 8)

def crownTapesInput {d : Nat} (s : Store d) : Store (crownTapeWork d) :=
  @twoStores (d+14+14) 26 (@twoStores (d+14) 12 (@twoStores d 12 s (fun _ => [])) (fun _ => []))
    (fun _ => [])

def crownTapesResult {d : Nat} (s : Store d) (inputs padded p a m : Nat) : Store (crownTapeWork d) :=
  let ms := endpointRangeStore 0 (a+m) (tape (ids a m)).reverse
  let hs := endpointRangeStore 0 padded (tape (helperIds padded inputs)).reverse
  let pub := endpointRangeStore 0 (3*inputs) (tape (publicIds inputs)).reverse
  let first := endpointRangeStore 0 (padded+p) (tape (publicIds inputs++ids padded p)).reverse
  @twoStores (d+14+14) 26 (@twoStores (d+14) 12 (@twoStores d 12 s ms) hs) (twoStores pub first)

theorem crownTapesOriginal_exact {d : Nat} (s : Store d) (i padded p a m : Nat) (j : Bank d) :
    crownTapesResult s i padded p a m (crownTapeOriginal j) = s j := by
  simp only [crownTapesResult,crownTapeOriginal,twoStores_left]

theorem crownTapes_exact {d : Nat} (s : Store d) (i padded p a m : Nat) :
    let q := crownTapesResult s i padded p a m
    q (crownMarkerTape d) = (tape (ids a m)).reverse ∧
    q (crownHelperTape d) = (tape (helperIds padded i)).reverse ∧
    q (crownPublicTape d) = (tape (publicIds i++ids padded p)).reverse := by
  simp only [crownTapesResult,crownMarkerTape,crownHelperTape,crownPublicTape,twoStores_left,twoStores_right]
  exact ⟨rfl,rfl,rfl⟩

private theorem pairStores {d : Nat} (s : Store d) (p q : Store 12) :
    @twoStores (d+14) 12 (@twoStores d 12 s p) q =
      @twoStores d 26 s (@twoStores 12 12 p q) := by
  funext k
  simp only [twoStores]
  split_ifs <;> try (exfalso; omega)
  all_goals first
    | exact congrArg s (Fin.ext rfl)
    | exact congrArg p (Fin.ext rfl)
    | apply congrArg q
      apply Fin.ext
      change k.val-(d+14+2) = k.val-(d+2)-(12+2)
      omega

private theorem blankTapes (a b : Nat) :
    @twoStores a b (fun _ => []) (fun _ => []) = fun _ => [] := by
  funext j
  unfold twoStores
  split <;> rfl

/-- Materialize all three input tapes of the compressed inner crown
from dimension registers of an earlier verified block. -/
theorem crownTapesAfter_runs {d : Nat} (s : Store d) (b : CrownTapeBanks d) (i padded p a m M : Nat)
    (hi : s b.publicInputs = marks i) (hd : s b.padded = marks padded)
    (hp : s b.firstPayload = marks p) (ha : s b.markersStart = marks a) (hm : s b.markersCount = marks m)
    (triangles : 3*i ≤ padded) (payload : padded+p ≤ M) (endMarker : a+m ≤ M) :
    ∃ t ≤ 200*(M+1)^2, (crownTapesAfter b).Run (crownTapesInput s) t (crownTapesResult s i padded p a m) := by
  let ms := endpointRangeStore 0 (a+m) (tape (ids a m)).reverse
  let hs := endpointRangeStore 0 padded (tape (helperIds padded i)).reverse
  let q := @twoStores d 12 s ms
  let r := @twoStores (d+14) 12 q hs
  let l := firstBanks (d+14) 12 ∘ firstBanks d 12
  obtain ⟨u,hu,A⟩ := consecutiveEndpointsAfter_runs s b.markersStart b.markersCount none a m M ha hm endMarker
  simp only [Option.map_none,Option.getD_none,List.length_nil,Nat.add_zero,List.append_nil] at hu A
  obtain ⟨v,hv,B⟩ := helperEndpointsAfter_runs q (firstBanks d 12 b.publicInputs) (firstBanks d 12 b.padded)
    i padded M ((twoStores_left _ _ _).trans hi) ((twoStores_left _ _ _).trans hd) triangles (by omega)
  have old (j : Bank d) : r (l j) = s j := (twoStores_left _ _ _).trans (twoStores_left _ _ _)
  obtain ⟨w,hw,C⟩ := publicPayloadEndpointsAfter_runs r (l b.publicInputs) (l b.padded) (l b.firstPayload)
    i padded p M ((old _).trans hi) ((old _).trans hd) ((old _).trans hp) (by omega) payload
  rw [pairStores,blankTapes 12 12,pairStores] at C
  have all := Block.seq_run (lift_first_run (fun _ : Bank 26 => [])
    (Block.seq_run (lift_first_run (fun _ : Bank 12 => []) A) B)) C
  refine ⟨u+v+w,?_,all⟩
  have a₁ := Nat.mul_le_mul_left (12*M+15) (show m ≤ M by omega)
  have a₂ := Nat.mul_le_mul_left (12*M+15) (show p ≤ M by omega)
  have a₃ := Nat.mul_le_mul_left (12*M+15) (show i ≤ M by omega)
  have a₄ := Nat.mul_le_mul_left 6 endMarker
  have square : M*M ≥ 0 := Nat.zero_le _
  nlinarith [Nat.zero_le M]

#print axioms crownTapesOriginal_exact
#print axioms crownTapes_exact
#print axioms crownTapesAfter_runs

end WidthPaper.ReductionComplete.Normalize
