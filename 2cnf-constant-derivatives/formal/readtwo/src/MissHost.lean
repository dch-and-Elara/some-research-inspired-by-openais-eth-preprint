import ClauseEffect
import SeekClause

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks LinearBlock
local infixl:53 " ◇> " => LinearBlock.seq
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def releaseHost := cond (occupied tip)
  (cond (one side) (writeEvent 5) (writeEvent 4) ◇> wipe tip (by decide) ◇> wipe side (by decide))
  (writeEvent 3 ◇> wipe anchor (by decide))

theorem release_code : releaseHost.code = miss := by
  simp only [releaseHost,miss,emitBySide,LinearBlock.cond,LinearBlock.seq,writeEvent,wipe,List.append_assoc]

theorem release_anchor (base : Bank Word) (a : Word) (cs : List NumClause) (acc : Word) (m : Nat)
    (bd : Bounded (sweepBank base (.anchor a) cs [] acc) m) :
    ∃ t ≤ releaseHost.factor*(m+1), Exec miss (sweepBank base (.anchor a) cs [] acc) t
      (sweepBank base .idle cs [] ((bytes [.forget 0]).reverse++acc)) := by
  obtain ⟨t,lim,run,_⟩ := releaseHost.runs _ m (by rfl) bd
  rw [release_code] at run
  have eq : releaseHost.eval (sweepBank base (.anchor a) cs [] acc) =
      sweepBank base .idle cs [] ((bytes [.forget 0]).reverse++acc) := by
    funext j
    fin_cases j <;> rfl
  rw [eq] at run
  exact ⟨t,lim,run⟩

theorem release_tip (base : Bank Word) (a v : Word) (b : Bool) (cs : List NumClause) (acc : Word) (m : Nat)
    (vn : v ≠ []) (bd : Bounded (sweepBank base (.tip a v b) cs [] acc) m) :
    ∃ t ≤ releaseHost.factor*(m+1), Exec miss (sweepBank base (.tip a v b) cs [] acc) t
      (sweepBank base (.anchor a) cs [] ((bytes [.forget (sideSlot b)]).reverse++acc)) := by
  obtain ⟨t,lim,run,_⟩ := releaseHost.runs _ m (by rfl) bd
  rw [release_code] at run
  have ne : occupied tip (tops (sweepBank base (.tip a v b) cs [] acc)) = true := by
    change v.head?.isSome = true
    simpa using vn
  have eq : releaseHost.eval (sweepBank base (.tip a v b) cs [] acc) =
      sweepBank base (.anchor a) cs [] ((bytes [.forget (sideSlot b)]).reverse++acc) := by
    simp only [releaseHost,LinearBlock.cond,ne,if_true,LinearBlock.seq]
    cases b <;> funext j <;> fin_cases j <;> rfl
  rw [eq] at run
  exact ⟨t,lim,run⟩

#print axioms release_anchor
#print axioms release_tip
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
