import ScheduleTriangleTableLoad

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

open private WidthPaper.ReductionComplete.Normalize.wireBagControl from ScheduleWireBagLoop

private abbrev ctrl := WidthPaper.ReductionComplete.Normalize.wireBagControl

private def realizeTableBag : Block 100 :=
  (liftBlock realizedEvent triangleEvent).seq (broadcastEventBag false)

private def appendTableBag : Block 114 :=
  copyForward (tableWork (eventBroadcast 8)) (tableControl 8) (tableControl 9)

private def advanceTable : Block 12 :=
  (changeOne 0 .pop).seq (changeOne 4 (.push true))

def triangleTableStep : Block 114 :=
  loadTriangleTableEvent.seq ((liftBlock tableWork realizeTableBag).seq
    (appendTableBag.seq ((liftBlock tableWork blankBanks).seq (liftBlock tableControl advanceTable))))

def triangleTableStepBudget (M : Nat) : Nat :=
  320*(70*M+36+27*triangleEventBudget M M M M M)+120

structure TriangleTableBounds (F : Emitter.RawCNF) (w M : Nat) (lhs rhs : List Nat) : Prop where
  wires : w ≤ M
  rows : F.length ≤ M
  raw : (numericCNFWire F).length ≤ M
  guards : lhs.length ≤ M
  left : (vertexRecords lhs).length ≤ M
  right : (vertexRecords rhs).length ≤ M

private theorem triangleEventBudget_le (F : Emitter.RawCNF) (w t M : Nat)
    (lhs rhs : List Nat) (h : TriangleTableBounds F w M lhs rhs) (event : t ≤ M) :
    triangleEventBudget M (numericCNFWire F).length F.length w t ≤ triangleEventBudget M M M M M := by
  have hw := h.wires
  have hr := h.rows
  have hb := h.raw
  unfold triangleEventBudget wireBagCycleBudget
  gcongr

private theorem advanceTable_runs (F : Emitter.RawCNF) (w left t : Nat) (lhs rhs : List Nat) (out : Word) :
    advanceTable.Run (triangleTableStore F w (left+1) t lhs rhs out) 4
      (triangleTableStore F w left (t+1) lhs rhs out) := by
  let s := triangleTableStore F w (left+1) t lhs rhs out
  let q := triangleTableStore F w left t lhs rhs out
  have A := changeOne_run (0 : Bank 12) .pop s
  have B := changeOne_run (4 : Bank 12) (.push true) q
  have a : put s 0 (StackOp.apply .pop (s 0)) = q := by
    funext j
    fin_cases j <;> rfl
  have b : put q 4 (StackOp.apply (.push true) (q 4)) =
      triangleTableStore F w left (t+1) lhs rhs out := by
    funext j
    fin_cases j <;> rfl
  rw [a] at A
  rw [b] at B
  exact Block.seq_run A B

set_option maxHeartbeats 2500000 in
/-- One physical iteration builds its bag, broadcasts both crown
segments in order, writes it to the table, and resets its work banks. -/
theorem triangleTableStep_runs (F : Emitter.RawCNF) (w left t M : Nat)
    (lhs rhs : List Nat) (out : Word) (short : ∀ row ∈ F, row.length ≤ 3)
    (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (same : lhs.length = rhs.length)
    (h : TriangleTableBounds F w M lhs rhs) (event : t ≤ M) :
    let b := numericTriangleBag w t F++lhs++rhs
    ∃ u ≤ triangleTableStepBudget M,
      triangleTableStep.Run
        (twoStores (triangleTableStore F w (left+1) t lhs rhs out) (fun _ : Bank 100 => [])) u
        (twoStores (triangleTableStore F w left (t+1) lhs rhs ((bagRecord b).reverse++out))
          (fun _ : Bank 100 => [])) := by
  dsimp only
  let s := triangleTableStore F w (left+1) t lhs rhs out
  let l := (vertexRecords lhs).reverse
  let r := (vertexRecords rhs).reverse
  let k := lhs.length
  let b := numericTriangleBag w t F
  let record := (bagRecord (b++lhs++rhs)).reverse
  let stamp := broadcastBagStore [] l r 0 k []
  let vs := selectedWireVertices F t 0 w
  let p : Store 86 := twoStores (twoStores (ctrl F 0 w t vs.length (vertexRecords vs).reverse)
      (fun _ : Bank 58 => [])) (triangleBagFieldStore 0 b.length (vertexRecords b).reverse)
  let q : Store 100 := twoStores p
    (broadcastBagStore (vertexRecords b).reverse l r b.length k (record++[]))
  let loaded := triangleTableEventStore F w t lhs rhs
  let load := triangleTableLoadTime F w t lhs rhs
  let z := triangleTableStore F w (left+1) t lhs rhs (record++out)
  let blank : Store 100 := fun _ => []
  have A : loadTriangleTableEvent.Run (twoStores s blank) load (twoStores s loaded) :=
    loadTriangleTableEvent_runs F w (left+1) t lhs rhs out
  obtain ⟨u,hu,B⟩ := triangleEvent_runs F w t M short bounded h.wires
  have B' : (liftBlock realizedEvent triangleEvent).Run loaded u (twoStores p stamp) :=
    lift_first_run stamp B
  have n := grow_on_bank B (eventOutput 4)
  have v := grow_on_bank B (eventOutput 8)
  change (marks b.length).length ≤ 0+u at n
  change (vertexRecords b).reverse.length ≤ 0+u at v
  simp only [marks_len,List.length_reverse,Nat.zero_add] at n v
  obtain ⟨a,ha,C⟩ := broadcastEventBag_runs p false b lhs rhs [] rfl rfl same
  have C' : (broadcastEventBag false).Run (twoStores p stamp) a q := C
  have core : (liftBlock tableWork realizeTableBag).Run (twoStores s loaded) (u+a) (twoStores s q) :=
    lift_next_run s (Block.seq_run B' C')
  let spent := load+u+a
  have whole := Block.seq_run A core
  have space (j : Bank 100) : (q j).length ≤ spent := by
    have fit := grow_on_bank whole (tableWork j)
    simp only [tableWork,twoStores_right] at fit
    change (q j).length ≤ 0+(load+(u+a)) at fit
    dsimp only [spent]
    omega
  have tape : q (eventBroadcast 8) = record := (twoStores_right ..).trans (List.append_nil _)
  have rb : record.length ≤ spent := by
    simpa only [tape] using space (eventBroadcast 8)
  have D := copyForward_runs (tableWork (eventBroadcast 8)) (tableControl 8) (tableControl 9)
    (bank_groups_disjoint _ _).symm (bank_groups_disjoint _ _).symm (by decide) (twoStores s q) rfl
  have dz : put s 8 (record++out) = z := by
    funext j
    fin_cases j <;> rfl
  have D' : appendTableBag.Run (twoStores s q) (6*record.length+2) (twoStores z q) := by
    simpa only [tableWork,tableControl,twoStores_right,twoStores_left,twoStores_put_first,tape,
      show s 8 = out from rfl,dz] using D
  obtain ⟨e,he,E⟩ := blankBanks_runs q spent space
  have next := lift_first_run blank (advanceTable_runs F w left t lhs rhs (record++out))
  have T := hu.trans (triangleEventBudget_le F w t M lhs rhs h event)
  have L : load ≤ 42*M+15 := by
    have a := h.wires
    have b := h.rows
    have c := h.raw
    have d := h.guards
    have e := h.left
    have f := h.right
    dsimp only [load,triangleTableLoadTime]
    omega
  have G : a ≤ 26*u+28*M+21 := by
    simp only [List.length_reverse] at ha
    have a := h.guards
    have b := h.left
    have c := h.right
    omega
  have S : spent ≤ 70*M+36+27*triangleEventBudget M M M M M := by
    dsimp only [spent]
    omega
  refine ⟨_,?_,Block.seq_run A (Block.seq_run core (Block.seq_run D'
    (Block.seq_run (lift_next_run z E) next)))⟩
  unfold triangleTableStepBudget
  omega

#print axioms triangleTableStep_runs

end WidthPaper.ReductionComplete.Normalize

