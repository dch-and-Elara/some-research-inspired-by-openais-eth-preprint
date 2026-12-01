import ScheduleBagRow

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private def degreeLeft := firstBanks 12 0
private def degreeRight := nextBanks 12 0

private def degreeCounter (n : Nat) : Store 0 := fun j => if j = 0 then marks n else []

def degreeStore (wire : Word) (needle acc : Nat) : Store 14 :=
  twoStores (hitStore wire needle false) (degreeCounter acc)

private def countDegreeStep : Block 14 :=
  (liftBlock degreeLeft scanHitRow).seq
    ((Block.test (nonempty (degreeLeft 8)) (changeOne (degreeRight 0) (.push true)) Block.skip).seq
      (changeOne (degreeLeft 8) .pop))

private theorem countDegreeStep_runs (row : List (Nat × Bool)) (tail : Word) (i M acc : Nat)
    (short : row.length ≤ 3) (inside : ∀ l ∈ row, l.1 ≤ M) (needle : i ≤ M) :
    ∃ t ≤ 36*M+167,
      countDegreeStep.Run (degreeStore (numericRowWire row++tail) i acc) t
        (degreeStore tail i (acc+(rowHits i row).toNat)) := by
  let br := rowHits i row
  let rest := hitStore tail i br
  let count := degreeCounter acc
  let r := twoStores rest count
  obtain ⟨u,hu,A⟩ := scanHitRow_runs row tail i M false short inside needle
  rw [Bool.false_or] at A
  have B := lift_first_run count A
  have test : nonempty (degreeLeft 8) (tops r) = br := by
    change (r (degreeLeft 8)).head?.isSome = br
    rw [show r (degreeLeft 8) = rest 8 from twoStores_left rest count 8,
      show rest 8 = if br then [true] else [] from rfl]
    cases br <;> rfl
  let after := degreeCounter (acc+br.toNat)
  have write : ∃ v ≤ 3,
      (Block.test (nonempty (degreeLeft 8)) (changeOne (degreeRight 0) (.push true)) Block.skip).Run
        r v (twoStores rest after) := by
    cases h : br
    · rw [h] at test
      have same : after = count := by
        dsimp only [after,count]
        rw [h]
        rfl
      rw [same]
      exact ⟨2,by decide,Block.test_no (cond := nonempty (degreeLeft 8))
        (yes := changeOne (degreeRight 0) (.push true)) test (Block.skip_run r)⟩
    · rw [h] at test
      have update := changeOne_run (degreeRight 0) (.push true) r
      have changeCount : put count 0 (StackOp.apply (.push true) (count 0)) = after := by
        dsimp only [after]
        rw [h]
        funext j
        fin_cases j <;> rfl
      change (changeOne (degreeRight 0) (.push true)).Run (twoStores rest count) 2
        (put (twoStores rest count) (nextBanks 12 0 0) _) at update
      rw [show r (degreeRight 0) = count 0 from twoStores_right rest count 0,
        twoStores_put_next,changeCount] at update
      exact ⟨3,le_rfl,Block.test_yes (cond := nonempty (degreeLeft 8)) (no := Block.skip) test update⟩
  obtain ⟨v,hv,C⟩ := write
  have clear := changeOne_run (degreeLeft 8) .pop (twoStores rest after)
  have fmt : put rest 8 (StackOp.apply .pop (rest 8)) = hitStore tail i false := by
    funext j
    cases h : br <;> dsimp only [rest] <;> rw [h] <;> fin_cases j <;> rfl
  simp only [degreeLeft,twoStores_left,twoStores_put_first,fmt] at clear
  exact ⟨u+(v+2),by omega,Block.seq_run B (Block.seq_run C clear)⟩

def countDegreeBlock : Block 14 := Block.loop (nonempty (degreeLeft 0)) countDegreeStep

/-- Count actual incident clauses by scanning the physical edge stream.
On the promised loopless positive graph this also counts endpoints for
degree and for the port rank in an edge prefix. -/
theorem countDegreeBlock_runs (F : Emitter.RawCNF) (i M acc : Nat)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (inside : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (needle : i ≤ M) :
    ∃ t ≤ (36*M+168)*F.length+1,
      countDegreeBlock.Run (degreeStore (numericCNFWire F) i acc) t
        (degreeStore [] i (acc+(F.filter (rowHits i)).length)) := by
  induction F generalizing acc with
  | nil =>
    have done : nonempty (degreeLeft 0) (tops (degreeStore [] i acc)) = false := by
      change (twoStores (hitStore [] i false) (degreeCounter acc) (degreeLeft 0)).head?.isSome = false
      rw [degreeLeft,twoStores_left]
      rfl
    simpa only [numericCNFWire,List.flatMap_nil,Nat.mul_zero,Nat.zero_add,List.length_nil,
      List.filter_nil,Nat.add_zero] using
      (show ∃ t ≤ 1, countDegreeBlock.Run (degreeStore [] i acc) t (degreeStore [] i acc)
        from ⟨1,le_rfl,Block.loop_done done⟩)
  | cons row F ih =>
    obtain ⟨u,hu,A⟩ := countDegreeStep_runs row (numericCNFWire F) i M acc
      (short row List.mem_cons_self) (inside row List.mem_cons_self) needle
    obtain ⟨v,hv,B⟩ := ih (acc+(rowHits i row).toNat)
      (fun r hr => short r (List.mem_cons_of_mem _ hr))
      (fun r hr => inside r (List.mem_cons_of_mem _ hr))
    have yes : nonempty (degreeLeft 0) (tops (degreeStore (numericRowWire row++numericCNFWire F) i acc)) =
        true := by
      change (twoStores _ (degreeCounter acc) (degreeLeft 0)).head?.isSome = true
      rw [degreeLeft,twoStores_left]
      rfl
    have all := Block.loop_step yes A B
    have amount : (acc+(rowHits i row).toNat)+(F.filter (rowHits i)).length =
        acc+((row::F).filter (rowHits i)).length := by
      cases h : rowHits i row
      · simp [h]
      · simp [h]
        omega
    rw [amount] at all
    refine ⟨u+v+1,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · simpa only [countDegreeBlock,numericCNFWire,List.flatMap_cons] using all

#print axioms countDegreeBlock_runs

end WidthPaper.ReductionComplete.Normalize

