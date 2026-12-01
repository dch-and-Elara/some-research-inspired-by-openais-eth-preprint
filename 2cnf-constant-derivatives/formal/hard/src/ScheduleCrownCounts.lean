import ScheduleCrownPadding
import TailBounds

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

private def dimStore (base inputs padded help : Nat) : Store 12 :=
  fun j => if j = 3 then marks base else if j = 4 then marks inputs
    else if j = 5 then marks padded else if j = 7 then marks help else []

def crownCountsInput (base inputs : Nat) : Store 26 :=
  twoStores (dimStore base inputs 0 0) (padStore 0 0)

def crownCountsResult (base inputs : Nat) : Store 26 :=
  let pad := CNFTrace.padCount (base-inputs)
  let padded := base+pad
  twoStores (dimStore base inputs padded (padded-inputs)) (padStore 0 pad)

private def baseMinusInputs : Block 12 :=
  (copyAdd 3 5 9).seq ((copyAdd 4 6 9).seq (subtract 5 6))

private theorem baseMinusInputs_runs (base inputs : Nat) :
    baseMinusInputs.Run (dimStore base inputs 0 0) (6*base+9*inputs+5)
      (dimStore base inputs (base-inputs) 0) := by
  let s := dimStore base inputs 0 0
  let a := dimStore base inputs base 0
  let b := put a 6 (marks inputs)
  have A := copyAdd_run (a := (3 : Bank 12)) (b := 5) (tmp := 9)
    (by decide) (by decide) (by decide) s base rfl rfl
  have onA : put s 5 (marks base++s 5) = a := by
    rw [show s 5 = [] from rfl,List.append_nil]
    funext j
    fin_cases j <;> rfl
  rw [onA] at A
  have B := copyAdd_run (a := (4 : Bank 12)) (b := 6) (tmp := 9)
    (by decide) (by decide) (by decide) a inputs rfl rfl
  rw [show a 6 = [] from rfl,List.append_nil] at B
  have C := subtract_run (a := (5 : Bank 12)) (b := 6) (by decide) b base inputs rfl rfl
  have form : put (put b 5 (marks (base-inputs))) 6 [] = dimStore base inputs (base-inputs) 0 := by
    funext j
    fin_cases j <;> rfl
  rw [form] at C
  have t : 6*base+2+(6*inputs+2+(3*inputs+1)) = 6*base+9*inputs+5 := by omega
  exact t ▸ Block.seq_run A (Block.seq_run B C)

private def finishCrownCounts : Block 12 :=
  (copyAdd 3 5 9).seq ((copyAdd 5 7 9).seq ((copyAdd 4 6 9).seq (subtract 7 6)))

private theorem finishCrownCounts_runs (base inputs pad : Nat) :
    finishCrownCounts.Run (dimStore base inputs pad 0) (6*base+6*(base+pad)+9*inputs+7)
      (dimStore base inputs (base+pad) (base+pad-inputs)) := by
  let p := base+pad
  let s := dimStore base inputs pad 0
  let a := dimStore base inputs p 0
  let b := dimStore base inputs p p
  let c := put b 6 (marks inputs)
  have A := copyAdd_run (a := (3 : Bank 12)) (b := 5) (tmp := 9)
    (by decide) (by decide) (by decide) s base rfl rfl
  rw [show s 5 = marks pad from rfl,marks_concat] at A
  have onA : put s 5 (marks p) = a := by
    funext j
    fin_cases j <;> rfl
  rw [onA] at A
  have B := copyAdd_run (a := (5 : Bank 12)) (b := 7) (tmp := 9)
    (by decide) (by decide) (by decide) a p rfl rfl
  have onB : put a 7 (marks p++a 7) = b := by
    rw [show a 7 = [] from rfl,List.append_nil]
    funext j
    fin_cases j <;> rfl
  rw [onB] at B
  have C := copyAdd_run (a := (4 : Bank 12)) (b := 6) (tmp := 9)
    (by decide) (by decide) (by decide) b inputs rfl rfl
  rw [show b 6 = [] from rfl,List.append_nil] at C
  have D := subtract_run (a := (7 : Bank 12)) (b := 6) (by decide) c p inputs rfl rfl
  have fmt : put (put c 7 (marks (p-inputs))) 6 [] = dimStore base inputs p (p-inputs) := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at D
  have time : 6*base+2+(6*p+2+(6*inputs+2+(3*inputs+1))) = 6*base+6*p+9*inputs+7 := by omega
  exact time ▸ Block.seq_run A (Block.seq_run B (Block.seq_run C D))

private def dimBank := firstBanks 12 12
private def padBank := nextBanks 12 12

def crownCountsBlock : Block 26 :=
  (liftBlock dimBank baseMinusInputs).seq
    ((move (dimBank 5) (padBank 0)).seq
      ((liftBlock padBank crownPadding).seq
        ((copyForward (padBank 8) (dimBank 5) (dimBank 9)).seq
          (liftBlock dimBank finishCrownCounts))))

/-- Count the padded old graph and the helpers actually inserted in the
crown. The machine needs only the base vertex and public-wire counts. -/
theorem crownCountsBlock_runs (base inputs : Nat) :
    ∃ t ≤ 27*base+18*inputs+67,
      crownCountsBlock.Run (crownCountsInput base inputs) t (crownCountsResult base inputs) := by
  let n := base-inputs
  let pad := CNFTrace.padCount n
  let s := dimStore base inputs n 0
  let a := dimStore base inputs 0 0
  let b := dimStore base inputs pad 0
  let k := padStore 0 pad
  have A := lift_first_run (padStore 0 0) (baseMinusInputs_runs base inputs)
  have B := move_run (dimBank 5) (padBank 0) (bank_groups_disjoint _ _).symm
    (twoStores s (padStore 0 0))
  simp only [dimBank,padBank,twoStores_left,twoStores_right,twoStores_put_first,twoStores_put_next,
    show s 5 = marks n from rfl,show padStore 0 0 0 = [] from rfl,marks_rev,marks_len,List.append_nil] at B
  have formL : put s 5 [] = a := by
    funext j
    fin_cases j <;> rfl
  have formR : put (padStore 0 0) 0 (marks n) = padStore n 0 := by
    funext j
    fin_cases j <;> rfl
  rw [formL,formR] at B
  obtain ⟨u,hu,C⟩ := crownPadding_runs n
  have diff : dimBank 5 ≠ dimBank 9 := fun h => (by decide : (5 : Bank 12) ≠ 9) (dimBank.injective h)
  have D := copyForward_runs (padBank 8) (dimBank 5) (dimBank 9)
    (bank_groups_disjoint _ _).symm (bank_groups_disjoint _ _).symm diff (twoStores a k)
    ((twoStores_left a k _).trans rfl)
  simp only [dimBank,padBank,twoStores_left,twoStores_right,twoStores_put_first,
    show k 8 = marks pad from rfl,show a 5 = [] from rfl,marks_len,List.append_nil] at D
  have form : put a 5 (marks pad) = b := by
    funext j
    fin_cases j <;> rfl
  rw [form] at D
  have E := lift_first_run k (finishCrownCounts_runs base inputs pad)
  have p : pad ≤ 3 := by
    unfold pad CNFTrace.padCount
    split
    · decide
    · split <;> decide
  have size : n ≤ base := Nat.sub_le _ _
  have run := Block.seq_run A (Block.seq_run B (Block.seq_run (lift_next_run a C)
    (Block.seq_run D E)))
  exact ⟨_,by omega,run⟩

theorem crownCounts_exact (g : Emitter.RawLayout) (inputs : Nat) (h : 3*inputs ≤ g.n) :
    let dim := firstBanks 12 12
    let pad := padding g inputs
    let q := crownCountsResult g.n inputs
    q (dim 5) = marks (g.n+pad) ∧
      q (dim 7) = marks (helperIds (g.n+pad) inputs).length := by
  dsimp only
  rw [padding_eq,helperIds_length (show 3*inputs ≤ g.n+CNFTrace.padCount (g.n-inputs) by omega)]
  exact ⟨rfl,rfl⟩

#print axioms crownCountsBlock_runs
#print axioms crownCounts_exact

end WidthPaper.ReductionComplete.Normalize

