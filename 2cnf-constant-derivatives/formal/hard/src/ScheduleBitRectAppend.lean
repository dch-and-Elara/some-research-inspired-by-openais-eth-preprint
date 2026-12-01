import ScheduleBitRect
import ScheduleRectAppend

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev tape := WidthPaper.ReductionComplete.Normalize.endpointWire
private abbrev markersIn := (firstBanks 28 28) ∘ (firstBanks 12 14)
private abbrev helpersIn := (nextBanks 28 28) ∘ (firstBanks 12 14)

private def splitPulls {d : Nat} (markers helpers bit : Bank d) : List (BankPull d 58 (markersIn 9)) :=
  [⟨markers,markersIn 0,by decide⟩,⟨helpers,helpersIn 0,by decide⟩,
   ⟨bit,markersIn 5,by decide⟩,⟨bit,helpersIn 5,by decide⟩]

private def splitAfter {d : Nat} (markers helpers bit : Bank d) (b : Bool) : Block (d+60) :=
  (pullPlan (markersIn 9) (splitPulls markers helpers bit)).seq
    (liftBlock (nextBanks d 58) (bitRectEndpointBlock b))

def appendBitRectAfter {d : Nat} (start markers helpers bit edges : Bank d) (b : Bool) : Block (d+60+42) :=
  let l := firstBanks d 58
  let r := nextBanks d 58
  (liftBlock (firstBanks (d+60) 40) (splitAfter markers helpers bit b)).seq
    (appendRectEdges (l start) (r (markersIn 8)) (r (helpersIn 8)) (l edges))

def bitRectangleBudget (M len : Nat) : Nat :=
  let tape := (2*M+1)*M
  30*tape+36*M+45+((11*M+11)*M+32*M+23)*(M+M)+18*len+
    13*((24*M+33)*2+1)+8*((29*M+31)*M+1)

private theorem endpointTapeBound (xs : List Nat) (M : Nat) (fit : ∀ x ∈ xs, x ≤ M) :
    (tape xs).length ≤ (2*M+1)*xs.length := by
  induction xs with
  | nil => simp [WidthPaper.ReductionComplete.Normalize.endpointWire]
  | cons x xs ih =>
    have now := fit x List.mem_cons_self
    have rest := ih (fun v hv => fit v (List.mem_cons_of_mem _ hv))
    simp only [WidthPaper.ReductionComplete.Normalize.endpointWire,List.flatMap_cons,
      List.length_append,List.length_cons,List.length_nil,Nat.mul_succ,ordinalField_marks,marks_len]
    change (List.flatMap ordinalField xs).length ≤ (2*M+1)*xs.length at rest
    omega

private theorem bitRectSubset (ms hs : List Nat) (j : Nat) (b : Bool) :
    ((bitRect ms hs j b).1).length ≤ ms.length ∧
    ((bitRect ms hs j b).2).length ≤ hs.length ∧
    (∀ x ∈ (bitRect ms hs j b).1, x ∈ ms) ∧
    (∀ x ∈ (bitRect ms hs j b).2, x ∈ hs) := by
  constructor
  · simpa only [bitRect,List.length_map,List.length_zipIdx] using
      List.length_filter_le (p := fun x : Nat × Nat => x.2.testBit j == b) (l := ms.zipIdx)
  constructor
  · simpa only [bitRect,List.length_map,List.length_zipIdx] using
      List.length_filter_le (p := fun x : Nat × Nat => x.2.testBit j != b) (l := hs.zipIdx)
  constructor
  all_goals
    intro x hx
    obtain ⟨⟨v,i⟩,hy,rfl⟩ := List.mem_map.mp hx
    rw [(List.mem_zipIdx' (List.mem_filter.mp hy).1).2]
    exact List.getElem_mem _

set_option maxHeartbeats 2500000 in
/-- The two rank filters and the actual rectangle edge writer now use
one running block with resident candidate tapes and a resident bit index. -/
theorem appendBitRectAfter_runs {d : Nat} (s : Store d)
    (start markers helpers bit edges : Bank d) (a j M : Nat) (ms hs : List Nat) (b : Bool) (old : Word)
    (sa : s start = marks a) (sm : s markers = tape ms) (sh : s helpers = tape hs)
    (sj : s bit = marks j) (se : s edges = old)
    (size : a+2 ≤ M) (jb : j ≤ M) (ml : ms.length ≤ M) (hl : hs.length ≤ M)
    (mv : ∀ v ∈ ms, v ≤ a) (hv : ∀ v ∈ hs, v ≤ a+2) :
    let p := bitRect ms hs j b
    ∃ t ≤ bitRectangleBudget M old.length, ∃ q : Store 26,
      (appendBitRectAfter start markers helpers bit edges b).Run
        (@twoStores (d+60) 40 (@twoStores d 58 s (fun _ => [])) (fun _ => [])) t
        (@twoStores (d+60) 40 (@twoStores d 58 s (bitRectEndpointOutput ms hs j b))
          (twoStores q (anchorStore [] (a+2)
            ((numericCNFWire ((rectEdges a p.1 p.2).map (fun e => [e.1,e.2]))).reverse++old)))) := by
  dsimp only
  let p := bitRect ms hs j b
  let z : Store 58 := fun _ => []
  let plan := splitPulls markers helpers bit
  have A := pullPlan_runs (markersIn 9) plan s z rfl
  have fmt : pulledStore plan s z = bitRectEndpointInput ms hs j := by
    simp only [plan,splitPulls,pulledStore,List.foldl_cons,List.foldl_nil,sm,sh,sj]
    funext k
    fin_cases k <;> first | rfl | exact List.append_nil _
  have clock : pullPlanTime plan s = 6*((tape ms).length+(tape hs).length)+12*j+9 := by
    simp only [plan,splitPulls,pullPlanTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sm,sh,sj,marks_len]
    omega
  rw [fmt,clock] at A
  obtain ⟨u,hu,B⟩ := bitRectEndpointBlock_runs ms hs j M b ml hl
    (fun v h => (mv v h).trans (by omega)) (fun v h => (hv v h).trans size) jb
  let q : Store (d+60) := @twoStores d 58 s (bitRectEndpointOutput ms hs j b)
  let l := firstBanks d 58
  let r := nextBanks d 58
  have a' : q (l start) = marks a := (twoStores_left _ _ _).trans sa
  have old' : q (l edges) = old := (twoStores_left _ _ _).trans se
  have lm : q (r (markersIn 8)) = (tape p.1).reverse :=
    (twoStores_right _ _ _).trans ((twoStores_left _ _ _).trans ((twoStores_left _ _ _).trans rfl))
  have rm : q (r (helpersIn 8)) = (tape p.2).reverse :=
    (twoStores_right _ _ _).trans ((twoStores_right _ _ _).trans ((twoStores_left _ _ _).trans rfl))
  obtain ⟨pl,pr,pv,pw⟩ := bitRectSubset ms hs j b
  obtain ⟨v,hv',rrect,C⟩ := appendRectEdges_runs q (l start) (r (markersIn 8)) (r (helpersIn 8))
    (l edges) a M p.1 p.2 old a' lm rm old' size (fun x hx => mv x (pv x hx)) (fun x hx => hv x (pw x hx))
  have left := lift_first_run (fun _ : Bank 40 => []) (Block.seq_run A (lift_next_run s B))
  have T (xs : List Nat) (len : xs.length ≤ M) (fit : ∀ v ∈ xs, v ≤ M) :
      (tape xs).length ≤ (2*M+1)*M :=
    (endpointTapeBound xs M fit).trans (Nat.mul_le_mul_left _ len)
  have m1 := T ms ml (fun x hx => (mv x hx).trans (by omega))
  have m2 := T hs hl (fun x hx => (hv x hx).trans size)
  have s1 := T p.1 (pl.trans ml) (fun x hx => (mv x (pv x hx)).trans (by omega))
  have s2 := T p.2 (pr.trans hl) (fun x hx => (hv x (pw x hx)).trans size)
  have c1 := Nat.mul_le_mul_left ((11*M+11)*M+32*M+23) (Nat.add_le_add ml hl)
  have c2 := Nat.mul_le_mul_left (29*M+31) (pl.trans ml)
  have c3 := Nat.mul_le_mul_left (29*M+31) (pr.trans hl)
  change v ≤ 24*a+18*old.length+9*((tape p.1).length+(tape p.2).length)+34+
    13*((24*M+33)*2+1)+7*((29*M+31)*p.1.length+1)+((29*M+31)*p.2.length+1) at hv'
  change (29*M+31)*p.1.length ≤ (29*M+31)*M at c2
  change (29*M+31)*p.2.length ≤ (29*M+31)*M at c3
  refine ⟨_,?_,rrect,Block.seq_run left C⟩
  simp only [bitRectangleBudget]
  omega

#print axioms appendBitRectAfter_runs

end WidthPaper.ReductionComplete.Normalize
