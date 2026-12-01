import SignedHostBagScan

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private abbrev left := firstBanks 12 0
private abbrev right := nextBanks 12 0

private def hitTape (w : Word) : Store 0 := fun i => if i=0 then w else []

def hostVectorStore (bags : Word) (v : Nat) (out : Word) : Store 14 :=
  twoStores (bagMemberStore bags 0 v false) (hitTape out)

private def recordHitOps (v : Tops 14) (i : Bank 14) : StackOp :=
  if i = left 8 then .pop
  else if i = right 0 then .push (nonempty (left 8) v) else .keep

private def recordHit : Block 14 := Block.atom recordHitOps

private theorem recordHit_runs (w : Word) (v : Nat) (out : Word) (b : Bool) :
    recordHit.Run (twoStores (bagMemberStore w 0 v b) (hitTape out)) 2
      (hostVectorStore w v (b::out)) := by
  have raw := Block.atom_run recordHitOps (twoStores (bagMemberStore w 0 v b) (hitTape out))
  have eq : update (recordHitOps (tops (twoStores (bagMemberStore w 0 v b) (hitTape out))))
      (twoStores (bagMemberStore w 0 v b) (hitTape out)) = hostVectorStore w v (b::out) := by
    funext i
    cases b <;> fin_cases i <;> rfl
  rw [eq] at raw
  exact raw

private def nextHostBit : Block 14 :=
  (liftBlock left readNextBag).seq recordHit

def hostVectorBlock : Block 14 := Block.loop (nonempty (left 0)) nextHostBit

/-- Read every old bag from the exact physical table. The result contains
one bit per actual old bag, in reverse order, and includes both false
and true bits (the false positions are not silently skipped). -/
theorem hostVectorBlock_runs (bags : List (List Nat)) (v M : Nat) (out : Word)
    (fit : ∀ b ∈ bags, ∀ i ∈ b, i ≤ M) :
    ∃ t ≤ (9*M+44)*(bags.map List.length).sum+8*bags.length+1,
      hostVectorBlock.Run (hostVectorStore (bagTable bags) v out) t
        (hostVectorStore [] v ((bags.map (fun b => decide (v ∈ b))).reverse++out)) := by
  induction bags generalizing out with
  | nil =>
    have no : nonempty (left 0) (tops (hostVectorStore [] v out)) = false := rfl
    simpa only [bagTable,List.flatMap_nil,List.map_nil,List.sum_nil,List.length_nil,Nat.mul_zero,
      Nat.zero_add,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, hostVectorBlock.Run (hostVectorStore [] v out) t (hostVectorStore [] v out)
        from ⟨1,le_rfl,Block.loop_done no⟩)
  | cons b bags ih =>
    let tail := bagTable bags
    let bit := decide (v ∈ b)
    let w := bagRecord b++tail
    have go : nonempty (left 0) (tops (hostVectorStore w v out)) = true := rfl
    obtain ⟨a,ha,A⟩ := readNextBag_runs b tail v M false (fit b List.mem_cons_self)
    rw [Bool.false_or] at A
    have first := Block.seq_run (lift_first_run (hitTape out) A) (recordHit_runs tail v out bit)
    obtain ⟨u,hu,B⟩ := ih (bit::out) (fun row h i hi => fit row (List.mem_cons_of_mem _ h) i hi)
    have run := Block.loop_step go first B
    refine ⟨a+2+u+1,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_succ]
      omega
    · simpa only [hostVectorBlock,bagTable,List.flatMap_cons,List.map_cons,List.reverse_cons,
        List.append_assoc,List.singleton_append,tail,bit,w] using run

#print axioms hostVectorBlock_runs

end WidthPaper.ReductionComplete.Normalize
