import SchedulePullBank
import ScheduleCrownOffsets

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def crownOffsetsAfter {d : Nat} (padded helpers dense bits : Bank d) (zero : Bool) :
    Block (d+20) :=
  (pullBank padded (0 : Bank 18) 18).seq
    ((pullBank helpers (1 : Bank 18) 18).seq
      ((pullBank dense (2 : Bank 18) 18).seq
        ((pullBank bits (3 : Bank 18) 18).seq
          (liftBlock (nextBanks d 18) (crownOffsetsBlock zero)))))

theorem crownOffsetsAfter_runs {d : Nat} (padded helpers dense bits : Bank d)
    (s : Store d) (a m n q M : Nat) (zero : Bool)
    (ha : s padded = marks a) (hm : s helpers = marks m)
    (hn : s dense = marks n) (hq : s bits = marks q)
    (cap : max (max a m) (max n q) ≤ M) (minCap : 3 ≤ M) :
    ∃ t ≤ 24*M+8+crownOffsetBudget M,
      (crownOffsetsAfter padded helpers dense bits zero).Run (twoStores s (fun _ : Bank 18 => [])) t
        (twoStores s (crownOffsetResult a m n q zero)) := by
  let e : Store 18 := fun _ => []
  let p := put e 0 (marks a)
  let h := put p 1 (marks m)
  let v := put h 2 (marks n)
  have A := pullBank_runs padded (0 : Bank 18) 18 (by decide) s e rfl
  have B := pullBank_runs helpers (1 : Bank 18) 18 (by decide) s p rfl
  have C := pullBank_runs dense (2 : Bank 18) 18 (by decide) s h rfl
  have D := pullBank_runs bits (3 : Bank 18) 18 (by decide) s v rfl
  simp only [ha,hm,hn,hq,marks_len,show e 0 = [] from rfl,show p 1 = [] from rfl,
    show h 2 = [] from rfl,show v 3 = [] from rfl,List.append_nil] at A B C D
  have form : put v 3 (marks q) = crownOffsetSeed a m n q := by
    funext j
    fin_cases j <;> rfl
  rw [form] at D
  obtain ⟨t,ht,E⟩ := crownOffsetsBlock_runs a m n q M zero cap minCap
  have all := Block.seq_run A (Block.seq_run B (Block.seq_run C (Block.seq_run D (lift_next_run s E))))
  obtain ⟨ab,cd⟩ := max_le_iff.mp cap
  obtain ⟨aM,mM⟩ := max_le_iff.mp ab
  obtain ⟨nM,qM⟩ := max_le_iff.mp cd
  exact ⟨_,by omega,all⟩

#print axioms crownOffsetsAfter_runs

end WidthPaper.ReductionComplete.Normalize
