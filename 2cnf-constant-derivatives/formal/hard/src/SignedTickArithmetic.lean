import SignedRankAfter
import SignedHostMachine

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private abbrev tickMain := firstBanks 12 16

def tickValue (h w o f m : Nat) : Nat := (h*w+o)*f+m

def emitTick : Block 30 :=
  (appendProductAfter 0 1 5).seq ((liftBlock tickMain (copyForward 2 5 9)).seq
    ((appendProductAfter 5 3 8).seq (liftBlock tickMain ((copyForward 4 8 9).seq (clear 5)))))

def tickCost (h w o f m : Nat) : Nat :=
  appendProductCost h w+6*o+2+appendProductCost (h*w+o) f+6*m+2+3*(h*w+o)+1

/-- Execute the actual arithmetic of an enter, old-edge, or closing tick
from its live host/offset and clock-width registers. -/
theorem emitTick_runs (s : Store 12) (h w o f m : Nat)
    (hs : s 0 = marks h) (ws : s 1 = marks w) (os : s 2 = marks o)
    (fs : s 3 = marks f) (ms : s 4 = marks m)
    (temporary : s 5 = []) (scratch : s 9 = []) :
    ∃ t ≤ tickCost h w o f m, emitTick.Run (twoStores s (emptyStore 16)) t
      (twoStores (put s 8 (marks (tickValue h w o f m)++s 8)) (emptyStore 16)) := by
  let epoch := h*w+o
  let a := put s 5 (marks (h*w))
  let b := put s 5 (marks epoch)
  let c := put b 8 (marks (epoch*f)++s 8)
  let d := put b 8 (marks (tickValue h w o f m)++s 8)
  obtain ⟨t₁,h₁,P⟩ := appendProductAfter_runs s 0 1 5 h w hs ws
  rw [temporary,List.append_nil] at P
  have E := copyForward_runs (2 : Bank 12) 5 9 (by decide) (by decide) (by decide)
    a ((put_other _ (by decide) _).trans scratch)
  rw [show a 2 = marks o from (put_other _ (by decide) _).trans os,
    show a 5 = marks (h*w) from put_here ..,marks_len,marks_concat,
    show o+h*w = epoch from Nat.add_comm _ _,
    show put a 5 (marks epoch) = b from put_again ..] at E
  obtain ⟨t₂,h₂,R⟩ := appendProductAfter_runs b 5 3 8 epoch f (put_here ..)
    ((put_other _ (by decide) _).trans fs)
  have b8 : b 8 = s 8 := put_other _ (by decide) _
  rw [b8] at R
  have K := copyForward_runs (4 : Bank 12) 8 9 (by decide) (by decide) (by decide) c
    ((put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans scratch))
  rw [show c 4 = marks m from (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans ms),
    show c 8 = marks (epoch*f)++s 8 from put_here ..,marks_len,← List.append_assoc,marks_concat,
    show m+epoch*f = tickValue h w o f m from Nat.add_comm _ _,
    show put c 8 (marks (tickValue h w o f m)++s 8) = d from put_again ..] at K
  have F := clear_run (5 : Bank 12) d
  have back : put d 5 [] = put s 8 (marks (tickValue h w o f m)++s 8) := by
    dsimp only [d,b]
    rw [put_commute _ 8 5 _ _ (by decide),put_again,← temporary,put_same]
  rw [show d 5 = marks epoch from (put_other _ (by decide) _).trans (put_here ..),marks_len,back] at F
  refine ⟨t₁+((6*o+2)+(t₂+((6*m+2)+(3*epoch+1)))),?_ ,?_⟩
  · change _ ≤ appendProductCost h w+6*o+2+appendProductCost epoch f+6*m+2+3*epoch+1
    omega
  · exact Block.seq_run P (Block.seq_run (lift_first_run (emptyStore 16) E)
      (Block.seq_run R (lift_first_run (emptyStore 16) (Block.seq_run K F))))

#print axioms emitTick_runs

end WidthPaper.ReductionComplete.Normalize

