import ScheduleTriangleTableSeed
import ScheduleCrownGuardLoad
import ScheduleCrownDimensions
import ScheduleTriangleBounds

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire CNFTrace CNFCompiler FinalTail

abbrev triangleTableAfterWork (d : Nat) := d+14+102

def triangleTableAfter {d : Nat} (base raw wires guards lhs rhs : Bank d) : Block (triangleTableAfterWork d) :=
  (liftBlock (firstBanks (d+14) 100) (triangleTableSeed base raw wires guards lhs rhs)).seq
    (liftBlock (nextBanks d 114) triangleTableLoop)

/-- The former edge-source dimensions and field tapes are read from
banks. The bag count and clause-event boundary are computed in the
machine before its event loop. -/
theorem triangleTableAfter_runs {d : Nat} (s : Store d) (base raw wires guards lhs rhs : Bank d)
    (F : Emitter.RawCNF) (w M : Nat) (l r : List Nat)
    (baseRead : s base = marks (3*(F.length+w))) (rawRead : s raw = (numericCNFWire F).reverse)
    (wiresRead : s wires = marks w) (guardsRead : s guards = marks l.length)
    (lhsRead : s lhs = (vertexRecords l).reverse) (rhsRead : s rhs = (vertexRecords r).reverse)
    (bound : TriangleTableBounds F w M l r) (events : F.length+w ≤ M)
    (short : ∀ row ∈ F, row.length ≤ 3) (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M)
    (same : l.length = r.length) :
    ∃ t ≤ 68*M+17+triangleTableBudget M,
      (triangleTableAfter base raw wires guards lhs rhs).Run
        (@twoStores (d+14) 100 (twoStores s (fun _ : Bank 12 => [])) (fun _ => [])) t
        (@twoStores d 114 s (twoStores
          (triangleTableStore F w 0 (F.length+w) l r (bagTable (triangleBroadcastBags F w 0 (F.length+w) l r)).reverse)
          (fun _ : Bank 100 => []))) := by
  let blank : Store 100 := fun _ => []
  let init := triangleTableStore F w (F.length+w) 0 l r []
  obtain ⟨a,ha,A⟩ := triangleTableSeed_runs s base raw wires guards lhs rhs F w M l r
    baseRead rawRead wiresRead guardsRead lhsRead rhsRead bound events
  obtain ⟨b,hb,B⟩ := triangleTableLoop_runs F w (F.length+w) 0 M l r [] short bounded same bound (by omega)
  simp only [Nat.zero_add,List.append_nil] at B
  have reframe : @twoStores (d+14) 100 (twoStores s init) blank = @twoStores d 114 s (twoStores init blank) := by
    funext j
    simp only [twoStores]
    by_cases h : j.val < d+2
    · have e : j.val < d+14+2 := by omega
      rw [dif_pos e,dif_pos h,dif_pos h]
    · rw [dif_neg h]
      by_cases g : j.val < d+14+2
      · have m : j.val-(d+2) < 12+2 := by omega
        rw [dif_pos g,dif_neg h,dif_pos m]
      · have m : ¬j.val-(d+2) < 12+2 := by omega
        rw [dif_neg g,dif_neg m]
  have front := lift_first_run blank A
  rw [reframe] at front
  have hi := hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (triangleTableStepBudget M+1) events) 1)
  exact ⟨a+b,Nat.add_le_add ha hi,Block.seq_run front (lift_next_run s B)⟩

#print axioms triangleTableAfter_runs

end WidthPaper.ReductionComplete.Normalize

