import SignedHostSweep
import SchedulePullBackward

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private def marksCounter (n : Nat) : Store 0 :=
  fun j => if j=0 then marks n else []

private abbrev countLeft := firstBanks 12 0
private abbrev countRight := nextBanks 12 0

def countingBagStore (w : Word) (n : Nat) (found : Bool) : Store 14 :=
  twoStores (bagMemberStore w 0 0 found) (marksCounter n)

private def bagCountStep : Block 14 :=
  (liftBlock countLeft readNextBag).seq (changeOne (countRight 0) (.push true))

def bagCountBlock : Block 14 := Block.loop (nonempty (countLeft 0)) bagCountStep

/-- Count each real record exactly once. Empty old bags still count. -/
theorem bagCountBlock_runs (bags : List (List Nat)) (n M : Nat) (found : Bool)
    (fit : ∀ b ∈ bags, ∀ i ∈ b, i ≤ M) :
    ∃ t ≤ (9*M+44)*(bags.map List.length).sum+8*bags.length+1,
      bagCountBlock.Run (countingBagStore (bagTable bags) n found) t
        (countingBagStore [] (n+bags.length) (found || (bags.any (fun b => decide (0 ∈ b))))) := by
  induction bags generalizing n found with
  | nil =>
    have off : nonempty (countLeft 0) (tops (countingBagStore [] n found)) = false := rfl
    exact ⟨1,by simp,by
      simpa only [List.length_nil,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add,
        List.any_nil,Bool.or_false,show bagTable [] = [] from rfl] using
        (show bagCountBlock.Run (countingBagStore [] n found) 1 (countingBagStore [] n found)
          from Block.loop_done off)⟩
  | cons b bs ih =>
    let w := bagTable bs
    let key := decide (0 ∈ b)
    let seen := found || key
    have yes : nonempty (countLeft 0) (tops (countingBagStore (bagTable (b::bs)) n found)) = true := rfl
    obtain ⟨u,hu,A⟩ := readNextBag_runs b w 0 M found (fit b List.mem_cons_self)
    let q := countingBagStore w n seen
    have B := changeOne_run (countRight 0) (.push true) q
    have inc : put q (countRight 0) (StackOp.apply (.push true) (q (countRight 0))) =
        countingBagStore w (n+1) seen := by
      simp only [q,countingBagStore,countRight,twoStores_right,twoStores_put_next,
        show marksCounter n 0 = marks n from rfl,StackOp.apply]
      apply congrArg (twoStores (bagMemberStore w 0 0 seen))
      funext j; fin_cases j <;> rfl
    rw [inc] at B
    obtain ⟨v,hv,C⟩ := ih (n+1) seen (fun b hb => fit b (List.mem_cons_of_mem _ hb))
    have R := Block.loop_step yes (Block.seq_run (lift_first_run (marksCounter n) A) B) C
    refine ⟨u+2+v+1,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_succ]
      omega
    · simpa only [List.length_cons,show n+(bs.length+1)=n+1+bs.length by omega,
        List.any_cons,Bool.or_assoc,seen,key] using R

def bagCountIndex (d : Nat) : Bank (d+16) := nextBanks d 14 (countRight 0)

def countBagsAfter {d : Nat} (table : Bank d) : Block (d+16) :=
  (pullBackward table (0 : Bank 14) 2 9).seq (liftBlock (nextBanks d 14) bagCountBlock)

theorem countBagsAfter_runs {d : Nat} (s : Store d) (table : Bank d)
    (bags : List (List Nat)) (M : Nat) (raw : s table = (bagTable bags).reverse)
    (fit : ∀ b ∈ bags, ∀ v ∈ b, v ≤ M) :
    ∃ t ≤ 9*(bagTable bags).length+3+(9*M+44)*(bags.map List.length).sum+8*bags.length+1,
      (countBagsAfter table).Run (twoStores s (emptyStore 14)) t
        (twoStores s (countingBagStore [] bags.length (bags.any (fun b => decide (0 ∈ b))))) := by
  have A := pullBackward_runs table (0 : Bank 14) 2 9 (by decide) (by decide)
    s (emptyStore 14) rfl rfl
  have fmt : put (emptyStore 14) 0 (bagTable bags) =
      countingBagStore (bagTable bags) 0 false := by
    funext j; fin_cases j <;> rfl
  rw [raw,List.length_reverse,List.reverse_reverse,show emptyStore 14 0 = [] from rfl,List.append_nil,fmt] at A
  obtain ⟨u,hu,B⟩ := bagCountBlock_runs bags 0 M false fit
  rw [Nat.zero_add,Bool.false_or] at B
  exact ⟨9*(bagTable bags).length+3+u,by omega,Block.seq_run A (lift_next_run s B)⟩

theorem bagCountIndex_read {d : Nat} (s : Store d) (a : Word) (n : Nat) (b : Bool) :
    (twoStores s (countingBagStore a n b)) (bagCountIndex d) = marks n :=
  (twoStores_right ..).trans ((twoStores_right ..).trans rfl)

private theorem vertexRecords_lower (b : List Nat) :
    b.length ≤ (vertexRecords b).length := by
  induction b with
  | nil => exact Nat.zero_le _
  | cons v bs ih =>
    simp only [vertexRecords,scalarStream,List.map_cons,List.flatMap_cons,List.length_append,
      scalarRecord,List.length_cons] at *
    omega

/-- Every physically supplied bag has a header and each entry occupies
at least one actual bit, so bag and occurrence counts are bounded by bits. -/
theorem bagTable_lower (bags : List (List Nat)) :
    bags.length ≤ (bagTable bags).length ∧ (bags.map List.length).sum ≤ (bagTable bags).length := by
  induction bags with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons b bs ih =>
    have entry := vertexRecords_lower b
    have len : (bagRecord b).length = ((ordinalField b.length).length+1)+(vertexRecords b).length := by
      simp only [bagRecord,List.length_append,scalarRecord,List.length_cons]
    simp only [bagTable,List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,List.sum_cons,len] at *
    constructor <;> omega

theorem edgeTape_lower (es : List EdgeIds) : es.length ≤ (positiveRowsWire es).length := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    rw [List.length_cons,positiveRow_cons,List.length_append]
    have p : 1 ≤ (numericRowWire (positiveRow e.1 e.2)).length := by
      unfold numericRowWire DenseInput.arityBits
      simp
    omega

#print axioms bagCountBlock_runs
#print axioms countBagsAfter_runs
#print axioms bagTable_lower

end WidthPaper.ReductionComplete.Normalize

