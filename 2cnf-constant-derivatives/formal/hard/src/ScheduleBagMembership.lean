import ScheduleBagPartition
import ScheduleBagIntervals

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private def firstProbe := firstBanks 14 14
private def secondProbe := nextBanks 14 14
private def probeInput : Bank 14 := firstBanks 12 0 0
private def probeNeedle : Bank 14 := firstBanks 12 0 4
private def probeFuel : Bank 14 := nextBanks 12 0 0
private def probeLeftHit : Bank 14 := nextBanks 12 0 1
private def probeRightHit : Bank 14 := firstBanks 12 0 8
private def probeCopyScratch : Bank 14 := firstBanks 12 0 7
private def probeVerdict : Bank 14 := firstBanks 12 0 5

private def cloneProbe (j : Bank 14) : Block 30 :=
  copyForward (firstProbe j) (secondProbe j) (secondProbe probeCopyScratch)

private def makeBothProbes : Block 30 :=
  (cloneProbe probeInput).seq
    ((cloneProbe probeNeedle).seq ((cloneProbe probeFuel).seq
      (changeOne (secondProbe probeFuel) (.push true))))

private theorem cloneProbe_runs (j : Bank 14) (s q : Store 14) (w : Word)
    (diff : j ≠ probeCopyScratch) (input : s j = w)
    (empty : q j = []) (scratch : q probeCopyScratch = []) :
    (cloneProbe j).Run (twoStores s q) (6*w.length+2) (twoStores s (put q j w)) := by
  have ne : secondProbe j ≠ secondProbe probeCopyScratch := fun h => diff (secondProbe.injective h)
  have r := copyForward_runs (firstProbe j) (secondProbe j) (secondProbe probeCopyScratch)
    (bank_groups_disjoint _ _) (bank_groups_disjoint _ _) ne (twoStores s q)
    ((twoStores_right s q _).trans scratch)
  simpa only [firstProbe,secondProbe,twoStores_left,twoStores_right,twoStores_put_next,input,
    empty,List.append_nil] using r

private theorem makeBothProbes_runs (F : Emitter.RawCNF) (i t : Nat) :
    makeBothProbes.Run
      (twoStores (prefixHitStore F i false t) (fun _ : Bank 14 => []))
      (6*(numericCNFWire F).length+6*i+6*t+8)
      (twoStores (prefixHitStore F i false t) (prefixHitStore F i false (t+1))) := by
  let s := prefixHitStore F i false t
  let b : Store 14 := fun _ => []
  let u := put b probeInput (numericCNFWire F)
  let v := put u probeNeedle (marks i)
  let y := put v probeFuel (marks t)
  have A := cloneProbe_runs probeInput s b (numericCNFWire F) (by decide) rfl rfl rfl
  have B := cloneProbe_runs probeNeedle s u (marks i) (by decide) rfl rfl rfl
  have C := cloneProbe_runs probeFuel s v (marks t) (by decide) rfl rfl rfl
  rw [marks_len] at B C
  have E := changeOne_run (secondProbe probeFuel) (.push true) (twoStores s y)
  have wire : put y probeFuel (StackOp.apply (.push true) (y probeFuel)) = prefixHitStore F i false (t+1) := by
    funext j
    fin_cases j <;> rfl
  simp only [secondProbe,twoStores_right,twoStores_put_next,wire] at E
  have r := Block.seq_run A (Block.seq_run B (Block.seq_run C E))
  have cost : 6*(numericCNFWire F).length+2+(6*i+2+(6*t+2+2)) = 6*(numericCNFWire F).length+6*i+6*t+8 := by omega
  rwa [cost] at r

private def boolBagProbe (fallback : Bool) (v : Tops 30) : Bool :=
  let before := nonempty (firstProbe probeLeftHit) v
  let after := nonempty (firstProbe probeRightHit) v
  let beforeInclusive := nonempty (secondProbe probeLeftHit) v
  (beforeInclusive && after) || (!(before || after) && fallback)

private def putProbeVerdict (fallback : Bool) : Block 30 :=
  Block.test (boolBagProbe fallback) (changeOne (secondProbe probeVerdict) (.push true))
    (changeOne (secondProbe probeVerdict) (.push false))

def bagProbeBlock (fallback : Bool) : Block 30 :=
  makeBothProbes.seq ((liftBlock firstProbe partitionHitBlock).seq
    ((liftBlock secondProbe partitionHitBlock).seq (putProbeVerdict fallback)))

theorem bagProbeFromCut_runs (F : Emitter.RawCNF) (i t M : Nat) (fallback : Bool)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (needle : i ≤ M) :
    let a := partitionHitStore i (t-F.length) ((F.take t).any (rowHits i)) ((F.drop t).any (rowHits i))
    let b := partitionHitStore i (t+1-F.length) ((F.take (t+1)).any (rowHits i)) ((F.drop (t+1)).any (rowHits i))
    let flag := ((F.take (t+1)).any (rowHits i) && (F.drop t).any (rowHits i)) ||
      (!(F.any (rowHits i)) && fallback)
    ∃ u ≤ 6*(numericCNFWire F).length+6*i+6*t+2*((72*M+328)*F.length+6)+11,
      (bagProbeBlock fallback).Run
        (twoStores (prefixHitStore F i false t) (fun _ : Bank 14 => [])) u
        (twoStores a (put b probeVerdict [flag])) := by
  dsimp only
  let l := (F.take t).any (rowHits i)
  let r := (F.drop t).any (rowHits i)
  let l' := (F.take (t+1)).any (rowHits i)
  let r' := (F.drop (t+1)).any (rowHits i)
  let a := partitionHitStore i (t-F.length) l r
  let b := partitionHitStore i (t+1-F.length) l' r'
  let flag := (l' && r) || (!(F.any (rowHits i)) && fallback)
  let raw := prefixHitStore F i false (t+1)
  have A := makeBothProbes_runs F i t
  obtain ⟨u,hu,B⟩ := partitionHitBlock_runs F i t M short bounded needle
  obtain ⟨v,hv,C⟩ := partitionHitBlock_runs F i (t+1) M short bounded needle
  have total : (l || r) = F.any (rowHits i) := by
    dsimp only [l,r]
    rw [← List.any_append,List.take_append_drop]
  have test : boolBagProbe fallback (tops (twoStores a b)) = flag := by
    have l₀ : nonempty (firstProbe probeLeftHit) (tops (twoStores a b)) = l := by
      change ((twoStores a b (firstProbe probeLeftHit)).head?).isSome = l
      rw [firstProbe,twoStores_left,show a probeLeftHit = if l then [true] else [] from rfl]
      cases l <;> rfl
    have r₀ : nonempty (firstProbe probeRightHit) (tops (twoStores a b)) = r := by
      change ((twoStores a b (firstProbe probeRightHit)).head?).isSome = r
      rw [firstProbe,twoStores_left,show a probeRightHit = if r then [true] else [] from rfl]
      cases r <;> rfl
    have l₁ : nonempty (secondProbe probeLeftHit) (tops (twoStores a b)) = l' := by
      change ((twoStores a b (secondProbe probeLeftHit)).head?).isSome = l'
      rw [secondProbe,twoStores_right,show b probeLeftHit = if l' then [true] else [] from rfl]
      cases l' <;> rfl
    simp only [boolBagProbe,l₀,r₀,l₁,total,flag]
  have write : (changeOne (secondProbe probeVerdict) (.push flag)).Run (twoStores a b) 2
      (twoStores a (put b probeVerdict [flag])) := by
    have next := changeOne_run (secondProbe probeVerdict) (.push flag) (twoStores a b)
    simp only [secondProbe,twoStores_right,twoStores_put_next,StackOp.apply,show b probeVerdict = [] from rfl] at next
    exact next
  have last : (putProbeVerdict fallback).Run (twoStores a b) 3 (twoStores a (put b probeVerdict [flag])) := by
    cases h : flag <;> rw [h] at test write
    · exact Block.test_no (cond := boolBagProbe fallback) (yes := changeOne (secondProbe probeVerdict) (.push true)) test write
    · exact Block.test_yes (cond := boolBagProbe fallback) (no := changeOne (secondProbe probeVerdict) (.push false)) test write
  exact ⟨_,by omega,Block.seq_run A (Block.seq_run (lift_first_run raw B)
    (Block.seq_run (lift_next_run a C) last))⟩

#print axioms bagProbeFromCut_runs

end WidthPaper.ReductionComplete.Normalize

