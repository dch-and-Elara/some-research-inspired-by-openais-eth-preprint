import ScheduleLocalPathBag

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def regularBagFrame (a : Nat) (l r : List Nat) (out : Word) : Store 100 :=
  twoStores (twoStores (fun _ : Bank 72 => []) (triangleBagFieldStore a 0 []))
    (broadcastBagStore [] (vertexRecords l).reverse (vertexRecords r).reverse 0 l.length out)

private def eraseLocalBag : Block 12 := (clear 4).seq (clear 8)
private def eraseBroadcastLocal : Block 12 := (clear 3).seq (clear 6)

def regularBagBlock (pair middle : Bool) : Block 100 :=
  (liftBlock realizedEvent (liftBlock eventOutput (writeLocalPathBag pair))).seq
    ((broadcastEventBag middle).seq ((liftBlock realizedEvent (liftBlock eventOutput eraseLocalBag)).seq
      (liftBlock eventBroadcast eraseBroadcastLocal)))

private theorem eraseLocalBag_runs (a : Nat) (b : List Nat) :
    eraseLocalBag.Run (triangleBagFieldStore a b.length (vertexRecords b).reverse)
      (3*b.length+3*(vertexRecords b).length+2) (triangleBagFieldStore a 0 []) := by
  let s := triangleBagFieldStore a b.length (vertexRecords b).reverse
  let p := triangleBagFieldStore a 0 (vertexRecords b).reverse
  have A := clear_run (4 : Bank 12) s
  have ap : put s 4 [] = p := by funext j; fin_cases j <;> rfl
  rw [ap,show s 4 = marks b.length from rfl,marks_len] at A
  have B := clear_run (8 : Bank 12) p
  have bp : put p 8 [] = triangleBagFieldStore a 0 [] := by funext j; fin_cases j <;> rfl
  rw [bp,show p 8 = (vertexRecords b).reverse from rfl,List.length_reverse] at B
  exact (show 3*b.length+1+(3*(vertexRecords b).length+1) = 3*b.length+3*(vertexRecords b).length+2 by omega) ▸
    Block.seq_run A B

private theorem eraseBroadcastLocal_runs (b l r : List Nat) (out : Word) :
    eraseBroadcastLocal.Run (broadcastBagStore (vertexRecords b).reverse (vertexRecords l).reverse
      (vertexRecords r).reverse b.length l.length out) (3*b.length+3*(vertexRecords b).length+2)
      (broadcastBagStore [] (vertexRecords l).reverse (vertexRecords r).reverse 0 l.length out) := by
  let s := broadcastBagStore (vertexRecords b).reverse (vertexRecords l).reverse
    (vertexRecords r).reverse b.length l.length out
  let p := broadcastBagStore (vertexRecords b).reverse (vertexRecords l).reverse
    (vertexRecords r).reverse 0 l.length out
  have A := clear_run (3 : Bank 12) s
  have ap : put s 3 [] = p := by funext j; fin_cases j <;> rfl
  rw [ap,show s 3 = marks b.length from rfl,marks_len] at A
  have B := clear_run (6 : Bank 12) p
  have bp : put p 6 [] = broadcastBagStore [] (vertexRecords l).reverse (vertexRecords r).reverse 0 l.length out := by
    funext j
    fin_cases j <;> rfl
  rw [bp,show p 6 = (vertexRecords b).reverse from rfl,List.length_reverse] at B
  exact (show 3*b.length+1+(3*(vertexRecords b).length+1) = 3*b.length+3*(vertexRecords b).length+2 by omega) ▸
    Block.seq_run A B

/-- Broadcast a physically generated local singleton or consecutive
pair. After writing the record, the local work registers are reset. -/
theorem regularBagBlock_runs (pair middle : Bool) (a : Nat) (l r : List Nat) (out : Word)
    (same : l.length = r.length) :
    let b := localPathBag pair a
    let row := if middle then l++b++r else b++l++r
    ∃ u ≤ 100*a+230+16*l.length+6*((vertexRecords l).length+(vertexRecords r).length),
      (regularBagBlock pair middle).Run (regularBagFrame a l r out) u
        (regularBagFrame a l r ((bagRecord row).reverse++out)) := by
  dsimp only
  let b := localPathBag pair a
  let row := if middle then l++b++r else b++l++r
  let z : Store 72 := fun _ => []
  let p := twoStores z (triangleBagFieldStore a b.length (vertexRecords b).reverse)
  let old := broadcastBagStore [] (vertexRecords l).reverse (vertexRecords r).reverse 0 l.length out
  let next := (bagRecord row).reverse++out
  let done := broadcastBagStore (vertexRecords b).reverse (vertexRecords l).reverse
    (vertexRecords r).reverse b.length l.length next
  obtain ⟨u,hu,A⟩ := writeLocalPathBag_runs pair a []
  simp only [List.append_nil] at A
  have A' := lift_first_run old (lift_next_run z A)
  obtain ⟨v,hv,B⟩ := broadcastEventBag_runs p middle b l r out rfl rfl same
  have B' : (broadcastEventBag middle).Run (twoStores p old) v (twoStores p done) := B
  have C := lift_first_run done (lift_next_run z (eraseLocalBag_runs a b))
  have D := lift_next_run (twoStores z (triangleBagFieldStore a 0 [])) (eraseBroadcastLocal_runs b l r next)
  have length : b.length ≤ 2 ∧ (vertexRecords b).length ≤ 4*a+7 := by
    cases pair <;> simp only [b,localPathBag,if_false,if_true,Bool.false_eq_true,List.length_nil,List.length_cons,
      vertexRecords,scalarStream,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      scalarRecord,ordinalField_marks,List.length_append,marks_len] <;> omega
  simp only [List.length_reverse] at hv
  exact ⟨_,by omega,Block.seq_run A' (Block.seq_run B' (Block.seq_run C D))⟩

#print axioms regularBagBlock_runs

end WidthPaper.ReductionComplete.Normalize

