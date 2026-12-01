import ScheduleBagFields
import TailPrimitives

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire FinalTail
open private WidthPaper.ReductionComplete.Normalize.writePayloadSingleton
  WidthPaper.ReductionComplete.Normalize.writePayloadSingleton_runs
  WidthPaper.ReductionComplete.Normalize.writePayloadPair
  WidthPaper.ReductionComplete.Normalize.writePayloadPair_runs from ScheduleBagFields

private def singletonBag := WidthPaper.ReductionComplete.Normalize.writePayloadSingleton
private def pairBag := WidthPaper.ReductionComplete.Normalize.writePayloadPair

private def payloadPairStep : Block 12 :=
  pairBag.seq ((changeOne 0 .pop).seq
    ((changeOne 3 (.push true)).seq (changeOne 4 (.push true))))

private theorem payloadPairStep_runs (n a : Nat) (out : Word) :
    payloadPairStep.Run (payloadBagStore (n+1) a out) (16*a+56)
      (payloadBagStore n (a+1) ((bagRecord [a,a+1]).reverse++out)) := by
  let written := (bagRecord [a,a+1]).reverse++out
  let s := payloadBagStore (n+1) a written
  let q := payloadBagStore n a written
  let r := put q 3 (marks (a+1))
  have A := WidthPaper.ReductionComplete.Normalize.writePayloadPair_runs (n+1) a out
  have B : (changeOne (0 : Bank 12) .pop).Run s 2 q := by
    have run := changeOne_run (0 : Bank 12) .pop s
    have eq : put s 0 (StackOp.apply .pop (s 0)) = q := by
      funext j
      fin_cases j <;> rfl
    rwa [eq] at run
  have C : (changeOne (3 : Bank 12) (.push true)).Run q 2 r := changeOne_run ..
  have D : (changeOne (4 : Bank 12) (.push true)).Run r 2 (payloadBagStore n (a+1) written) := by
    have run := changeOne_run (4 : Bank 12) (.push true) r
    have eq : put r 4 (StackOp.apply (.push true) (r 4)) = payloadBagStore n (a+1) written := by
      funext j
      fin_cases j <;> rfl
    rwa [eq] at run
  rw [show 16*a+56 = (16*a+50)+(2+(2+2)) by omega]
  exact Block.seq_run A (Block.seq_run B (Block.seq_run C D))

private def payloadPairs : Block 12 := Block.loop (nonempty 0) payloadPairStep

private def pairBags : Nat → Nat → List (List Nat)
  | 0, _ => []
  | n+1, a => [a,a+1]::pairBags n (a+1)

private theorem payloadPairs_runs (n a M : Nat) (out : Word) (fit : a+n ≤ M) :
    ∃ t ≤ (16*M+57)*n+1, payloadPairs.Run (payloadBagStore n a out) t
      (payloadBagStore 0 (a+n) ((bagTable (pairBags n a)).reverse++out)) := by
  induction n generalizing a out with
  | zero =>
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,pairBags,bagTable,List.flatMap_nil,
      List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, payloadPairs.Run (payloadBagStore 0 a out) t (payloadBagStore 0 a out)
        from ⟨1,le_rfl,Block.loop_done rfl⟩)
  | succ n ih =>
    have A := payloadPairStep_runs n a out
    obtain ⟨u,hu,B⟩ := ih (a+1) ((bagRecord [a,a+1]).reverse++out) (by omega)
    have more : nonempty 0 (tops (payloadBagStore (n+1) a out)) = true := rfl
    have run := Block.loop_step more A B
    rw [show a+1+n = a+(n+1) by omega] at run
    refine ⟨16*a+56+u+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · simpa only [payloadPairs,pairBags,bagTable,List.flatMap_cons,
        List.reverse_append,List.append_assoc] using run

private theorem pairBags_exact (n a : Nat) :
    pairBags n a = (pathPairs a (n+1)).map (fun (x,y) => [x,y]) := by
  have ranges (k j : Nat) : pairBags k j = (List.range k).map (fun i => [j+i,j+i+1]) := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [pairBags,ih,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
      congr 1
      apply congrArg (fun f => (List.range k).map f)
      funext i
      dsimp only [Function.comp_def]
      rw [show j+1+i = j+(i+1) by omega]
  rw [ranges]
  have idsZip : pathPairs a (n+1) = (List.range n).map (fun j => (a+j,a+j+1)) := by
    unfold pathPairs ids
    apply List.ext_getElem
    · simp
    · intro j h h'
      simp only [List.getElem_zip,List.getElem_map,List.getElem_range,List.getElem_tail]
      congr 1
  rw [idsZip,List.map_map]
  rfl

private theorem pathBags_succ (n a : Nat) :
    pathBags a (n+1) = [a]::pairBags n a := by
  rw [pairBags_exact]
  unfold pathBags ids
  rw [List.range_succ_eq_map]
  rfl

private def writeNonemptyPathBags : Block 12 :=
  singletonBag.seq ((changeOne 0 .pop).seq payloadPairs)

def payloadBagsBlock : Block 12 :=
  Block.test (nonempty 0) writeNonemptyPathBags Block.skip

/-- Physical path decomposition of a padding or payload path,
including the leading singleton bag and the empty path case.
All counts and endpoints advance in actual stack registers. -/
theorem payloadBagsBlock_runs (n a M : Nat) (out : Word) (fit : a+n ≤ M) :
    ∃ t ≤ (16*M+57)*n+8*M+28,
      payloadBagsBlock.Run (payloadBagStore n a out) t
        (payloadBagStore 0 (a+(n-1)) ((bagTable (pathBags a n)).reverse++out)) := by
  cases n with
  | zero =>
    have h : nonempty 0 (tops (payloadBagStore 0 a out)) = false := rfl
    have s := Block.test_no (yes := writeNonemptyPathBags) h (Block.skip_run (payloadBagStore 0 a out))
    exact ⟨2,by omega,s⟩
  | succ n =>
    let written := (bagRecord [a]).reverse++out
    have A := WidthPaper.ReductionComplete.Normalize.writePayloadSingleton_runs (n+1) a out
    have B : (changeOne (0 : Bank 12) .pop).Run (payloadBagStore (n+1) a written) 2
        (payloadBagStore n a written) := by
      have run := changeOne_run (0 : Bank 12) .pop (payloadBagStore (n+1) a written)
      have eq : put (payloadBagStore (n+1) a written) 0
          (StackOp.apply .pop (payloadBagStore (n+1) a written 0)) = payloadBagStore n a written := by
        funext j
        fin_cases j <;> rfl
      rwa [eq] at run
    obtain ⟨v,hv,C⟩ := payloadPairs_runs n a M written (by omega)
    have more : nonempty 0 (tops (payloadBagStore (n+1) a out)) = true := rfl
    have all := Block.test_yes (no := Block.skip) more (Block.seq_run A (Block.seq_run B C))
    rw [pathBags_succ]
    refine ⟨8*a+24+(2+v)+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · simpa only [writeNonemptyPathBags,singletonBag,Nat.succ_sub_one,bagTable,List.flatMap_cons,
        List.reverse_append,List.append_assoc,written] using all

#print axioms payloadBagsBlock_runs

end WidthPaper.ReductionComplete.Normalize

