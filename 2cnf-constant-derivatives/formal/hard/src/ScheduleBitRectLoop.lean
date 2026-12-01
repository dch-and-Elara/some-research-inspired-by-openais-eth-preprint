import ScheduleRectLoopStep

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

def rectStream (a : Nat) (pairs : List (List Nat × List Nat)) : Word :=
  numericCNFWire ((rectWrite a pairs).map fun e => [e.1,e.2])

private theorem rectStream_cons (a : Nat) (p : List Nat × List Nat) (ps : List (List Nat × List Nat)) :
    rectStream a (p::ps) = rectWire a p++rectStream (a+3) ps := by
  cases p
  simp only [rectStream,rectWrite,rectWire,List.map_append,numericCNFWire,List.flatMap_append]

private theorem bitRects_ids_succ (ms hs : List Nat) (j n : Nat) :
    bitRects ms hs (ids j (n+1)) =
      bitRect ms hs j false :: bitRect ms hs j true :: bitRects ms hs (ids (j+1) n) := by
  have h : ids j (n+1) = j::ids (j+1) n := by
    simp only [ids,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    change j+(i+1) = j+1+i
    omega
  rw [h]
  rfl

private def advanceBit : Block 114 :=
  (changeOne (rectLoopBank 0) .pop).seq (changeOne (rectLoopBank 2) (.push true))

private theorem advanceBit_runs (n a j : Nat) (ms hs : List Nat) (edges : Word) :
    advanceBit.Run (rectLoopFrame (rectLoopStore (n+1) a j ms hs edges)) 4
      (rectLoopFrame (rectLoopStore n a (j+1) ms hs edges)) := by
  let s := rectLoopStore (n+1) a j ms hs edges
  let q := rectLoopStore n a j ms hs edges
  have A := changeOne_run (rectLoopBank 0) .pop (rectLoopFrame s)
  have B := changeOne_run (rectLoopBank 2) (.push true) (rectLoopFrame q)
  have x : rectLoopFrame s (rectLoopBank 0) = marks (n+1) :=
    (twoStores_left _ _ _).trans ((twoStores_left _ _ _).trans rfl)
  have y : rectLoopFrame q (rectLoopBank 2) = marks j :=
    (twoStores_left _ _ _).trans ((twoStores_left _ _ _).trans rfl)
  have pop : put s 0 (marks n) = q := by funext k; fin_cases k <;> rfl
  have push : put q 2 (marks (j+1)) = rectLoopStore n a (j+1) ms hs edges := by
    funext k
    fin_cases k <;> rfl
  rw [x,show StackOp.apply .pop (marks (n+1)) = marks n from rfl] at A
  rw [y,show StackOp.apply (.push true) (marks j) = marks (j+1) from rfl] at B
  simp only [rectLoopBank,rectLoopFrame,twoStores_put_first,pop] at A
  simp only [rectLoopBank,rectLoopFrame,twoStores_put_first,push] at B
  exact Block.seq_run A B

private def rectPair : Block 114 := (rectLoopStep false).seq ((rectLoopStep true).seq advanceBit)

def bitRectLoop : Block 114 := Block.loop (nonempty (rectLoopBank 0)) rectPair

set_option maxHeartbeats 3200000 in
/-- Both orientations of each remaining bit are dispatched in canonical
order. The cap L accounts for the accumulated physical tape once, using
a separately verified bound for each appended rectangle. -/
theorem bitRectLoop_runs (n a j M L : Nat) (ms hs : List Nat) (edges : Word)
    (size : a+6*n ≤ M) (bits : j+n ≤ M) (ml : ms.length ≤ M) (hl : hs.length ≤ M)
    (mv : ∀ x ∈ ms, x ≤ a) (hv : ∀ x ∈ hs, x ≤ a)
    (length : edges.length+2*n*bitRectangleBudget M 0 ≤ L) :
    ∃ t ≤ (2*rectLoopStepBudget M L+5)*n+1,
      bitRectLoop.Run (rectLoopFrame (rectLoopStore n a j ms hs edges)) t
        (rectLoopFrame (rectLoopStore 0 (a+6*n) (j+n) ms hs
          ((rectStream a (bitRects ms hs (ids j n))).reverse++edges))) := by
  induction n generalizing a j edges with
  | zero =>
    have h : nonempty (rectLoopBank 0) (tops (rectLoopFrame (rectLoopStore 0 a j ms hs edges))) = false := by
      change (rectLoopFrame (rectLoopStore 0 a j ms hs edges) (rectLoopBank 0)).head?.isSome = false
      simp only [rectLoopBank,rectLoopFrame,twoStores_left]
      rfl
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,show ids j 0 = [] from rfl,
      show rectStream a (bitRects ms hs []) = [] from rfl,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, bitRectLoop.Run (rectLoopFrame (rectLoopStore 0 a j ms hs edges)) t
        (rectLoopFrame (rectLoopStore 0 a j ms hs edges)) from ⟨1,le_rfl,Block.loop_done h⟩)
  | succ n ih =>
    let G := bitRectangleBudget M 0
    let f := rectWire a (bitRect ms hs j false)
    let z := rectWire (a+3) (bitRect ms hs j true)
    let mid := f.reverse++edges
    let out := z.reverse++mid
    have fit₁ : a+2 ≤ M := by omega
    have fit₂ : a+3+2 ≤ M := by omega
    have jM : j ≤ M := by omega
    have move₁ (v : Nat) (h : v ∈ hs) : v ≤ a+2 := (hv v h).trans (by omega)
    have move₂ (v : Nat) (h : v ∈ ms) : v ≤ a+3 := (mv v h).trans (by omega)
    have move₃ (v : Nat) (h : v ∈ hs) : v ≤ a+3+2 := (hv v h).trans (by omega)
    have fbound : f.length ≤ G := rectWire_bound a j M ms hs false fit₁ jM ml hl mv move₁
    have zbound : z.length ≤ G := rectWire_bound (a+3) j M ms hs true fit₂ jM ml hl move₂ move₃
    have reserve : edges.length+2*n*G+2*G ≤ L := by
      change edges.length+2*(n+1)*G ≤ L at length
      rw [Nat.mul_succ 2 n,Nat.add_mul] at length
      omega
    have midLen : mid.length ≤ L := by
      simp only [mid,List.length_append,List.length_reverse]
      omega
    have outLen : out.length+2*n*G ≤ L := by
      simp only [out,mid,List.length_append,List.length_reverse]
      omega
    obtain ⟨u,hu,A⟩ := rectLoopStep_runs (n+1) a j M L ms hs false edges
      fit₁ jM ml hl mv move₁ (by omega)
    obtain ⟨v,hv',B⟩ := rectLoopStep_runs (n+1) (a+3) j M L ms hs true mid
      fit₂ jM ml hl move₂ move₃ midLen
    have adjust := advanceBit_runs n (a+6) j ms hs out
    rw [show a+3+3 = a+6 by omega] at B
    have C : rectPair.Run _ (u+(v+4)) _ := Block.seq_run A (Block.seq_run B adjust)
    obtain ⟨w,hw,D⟩ := ih (a+6) (j+1) out (by omega) (by omega)
      (fun x hx => (mv x hx).trans (by omega)) (fun x hx => (hv x hx).trans (by omega)) outLen
    have more : nonempty (rectLoopBank 0) (tops (rectLoopFrame (rectLoopStore (n+1) a j ms hs edges))) = true := by
      change (rectLoopFrame (rectLoopStore (n+1) a j ms hs edges) (rectLoopBank 0)).head?.isSome = true
      simp only [rectLoopBank,rectLoopFrame,twoStores_left]
      rfl
    have all := Block.loop_step more C D
    rw [show a+6+6*n = a+6*(n+1) by omega,show j+1+n = j+(n+1) by omega] at all
    refine ⟨u+(v+4)+w+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [bitRects_ids_succ,rectStream_cons,rectStream_cons,show a+3+3 = a+6 by omega]
      simpa only [bitRectLoop, f,z,mid,out,List.reverse_append,List.append_assoc] using all

#print axioms bitRectLoop_runs

end WidthPaper.ReductionComplete.Normalize
