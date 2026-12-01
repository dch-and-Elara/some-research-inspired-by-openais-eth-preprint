import ScheduleSeedFields

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

structure SeedBanks (d : Nat) where
  table : Bank d
  width : Bank d
  halfPins : Bank d
  remaining : Bank d
  fresh : Bank d
  seed : Bank d

private def loadSeedBank {d : Nat} (source : Bank d) (j : Bank 60) : Block (d+62) :=
  copyForward (firstBanks d 60 source) (nextBanks d 60 j) (nextBanks d 60 scheduleScratch)

private theorem loadSeedBank_runs {d : Nat} (source : Bank d) (j : Bank 60)
    (src : Store d) (tgt : Store 60) (out : Word)
    (diff : j ≠ scheduleScratch) (empty : tgt j = []) (blank : tgt scheduleScratch = [])
    (value : src source = out) :
    (loadSeedBank source j).Run (twoStores src tgt) (6*out.length+2)
      (twoStores src (put tgt j out)) := by
  let l := firstBanks d 60
  let r := nextBanks d 60
  have apart : r j ≠ r scheduleScratch := fun eq => diff (r.injective eq)
  have a := copyForward_runs (l source) (r j) (r scheduleScratch) (bank_groups_disjoint _ _)
    (bank_groups_disjoint _ _) apart (twoStores src tgt) ((twoStores_right src tgt _).trans blank)
  dsimp only [l,r] at a
  simpa only [twoStores_left,twoStores_right,twoStores_put_next,value,empty,List.append_nil] using a

def loadScheduleSeed {d : Nat} (src : SeedBanks d) (zero : Bool) : Block (d+62) :=
  (loadSeedBank src.table (scheduleBank 0)).seq
    ((loadSeedBank src.width (scheduleBank 18)).seq
      ((loadSeedBank src.halfPins (scheduleBank 2)).seq
        ((loadSeedBank src.remaining (scheduleBank 15)).seq
          ((loadSeedBank src.fresh (scheduleBank 6)).seq
            ((loadSeedBank src.seed (scheduleBank 7)).seq
              (liftBlock (nextBanks d 60) (liftBlock scheduleBank (primeSchedule zero))))))))

theorem loadScheduleSeed_runs {d : Nat} (src : SeedBanks d) (zero : Bool) (q : Store d)
    (table seed : Word) (n k : Nat)
    (T : q src.table = table) (K : q src.width = marks k) (P : q src.halfPins = marks (2*n))
    (N : q src.remaining = marks n) (F : q src.fresh = marks (2*n+k+seedExtra zero))
    (W : q src.seed = seed) :
    ∃ t ≤ 6*(table.length+seed.length)+100*n+50*k+320,
      (loadScheduleSeed src zero).Run (twoStores q (fun _ : Bank 60 => [])) t
        (twoStores q (scheduleFrame (primedScheduleStore table seed n k zero))) := by
  let blank : Store 60 := fun _ => []
  let z₁ := put blank (scheduleBank 0) table
  let z₂ := put z₁ (scheduleBank 18) (marks k)
  let z₃ := put z₂ (scheduleBank 2) (marks (2*n))
  let z₄ := put z₃ (scheduleBank 15) (marks n)
  let z₅ := put z₄ (scheduleBank 6) (marks (2*n+k+seedExtra zero))
  let z₆ := put z₅ (scheduleBank 7) seed
  have a := loadSeedBank_runs src.table (scheduleBank 0) q blank table (by decide) rfl rfl T
  have b := loadSeedBank_runs src.width (scheduleBank 18) q z₁ (marks k) (by decide) rfl rfl K
  have c := loadSeedBank_runs src.halfPins (scheduleBank 2) q z₂ (marks (2*n)) (by decide) rfl rfl P
  have e := loadSeedBank_runs src.remaining (scheduleBank 15) q z₃ (marks n) (by decide) rfl rfl N
  have f := loadSeedBank_runs src.fresh (scheduleBank 6) q z₄ (marks (2*n+k+seedExtra zero)) (by decide) rfl rfl F
  have g := loadSeedBank_runs src.seed (scheduleBank 7) q z₅ seed (by decide) rfl rfl W
  have format : z₆ = scheduleFrame (seedEntryStore table seed n k (2*n+k+seedExtra zero)) := by
    funext j
    fin_cases j <;> rfl
  change (loadSeedBank src.seed (scheduleBank 7)).Run (twoStores q z₅) _ (twoStores q z₆) at g
  rw [format] at g
  obtain ⟨u,hu,primed⟩ := primeSchedule_runs table seed n k zero
  have h := lift_next_run q (lift_first_run (fun _ : Bank 40 => []) primed)
  have run := Block.seq_run a (Block.seq_run b (Block.seq_run c (Block.seq_run e (Block.seq_run f (Block.seq_run g h)))))
  refine ⟨_,?_,run⟩
  simp only [marks_len]
  have bound : seedExtra zero ≤ 5 := by cases zero <;> decide
  omega

#print axioms loadScheduleSeed_runs

end WidthPaper.ReductionComplete.Normalize
