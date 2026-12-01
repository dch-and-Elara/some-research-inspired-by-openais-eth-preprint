import CanonicalMeasuredWidth
import ScheduleSharedInput
import ScheduleGuardedWord
import DenseCompareBlock
import PhysicalPhases

set_option autoImplicit false
namespace WidthPaper.Corollaries
open WidthPaper.ReadTwo FinalHard.Blocks ReductionComplete ReductionComplete.Normalize ReductionComplete.StackWire
open private WidthPaper.ReductionComplete.FrameLoad.checked_natWord from ReductionHeaderWords

def budgetLoader : Block 5 := FrameLoad.loadHeaders.seq (move 2 6)

/-- Genuine binary parsing of n and budget, preserving output and two comparison scratch banks. -/
theorem budget_from_raw (x : PathInstance) :
    ∃ t ≤ 7*x.word.length+14, ∃ s,
      budgetLoader.Run (budgetLoader.machine.initial x.word).stack t s ∧
      s 6 = StackHeader.payload x.budget ∧ s 2 = [] ∧ s 3 = [] ∧ s 1 = [] := by
  let rest := listWord (fun p : Literal x.n × Literal x.n => literalWord p.1 ++ literalWord p.2) x.clauses
    ++ listWord (listWord fun i : Fin x.n => natWord i.val) x.bags
  have word : x.word = natWord x.n ++ (natWord x.budget ++ rest) := by
    simp [PathInstance.word,rest,List.append_assoc]
  have read : FrameLoad.readHeaders x.word = some (StackHeader.payload x.n,StackHeader.payload x.budget,rest) := by
    rw [word]
    simp [FrameLoad.readHeaders,WidthPaper.ReductionComplete.FrameLoad.checked_natWord]
  let base : Store 5 := fun _ => []
  obtain ⟨u,hu,A⟩ := FrameLoad.loadHeaders_ok base read
  let v := FrameLoad.registers (put base 5 (StackHeader.payload x.n++base 5)) rest
    (StackHeader.payload x.budget).reverse [] [true]
  change FrameLoad.loadHeaders.Run (FrameLoad.registers base x.word [] [] []) u v at A
  have start : (budgetLoader.machine.initial x.word).stack = FrameLoad.registers base x.word [] [] [] := by
    funext i; fin_cases i <;> rfl
  rw [← start] at A
  have B := move_run (2 : Bank 5) 6 (by decide) v
  have v2 : v 2 = (StackHeader.payload x.budget).reverse := rfl
  have v6 : v 6 = [] := rfl
  simp only [v2,v6,List.length_reverse,List.reverse_reverse,List.append_nil] at B
  have hlen : (StackHeader.payload x.budget).length ≤ x.word.length := by
    rw [word]; simp only [List.length_append,natWord,StackHeader.payload,List.length_cons,List.length_nil,
      List.length_replicate] ; omega
  exact ⟨_,by omega,_,Block.seq_run A B,put_here ..,rfl,rfl,rfl⟩

/-- Zero-width output denotes absence. Every present count uses canonical nonempty binary. -/
def costWord : Option Nat → Word | none => [] | some n => StackHeader.payload n

def withinBudget (k : Nat) : Option Nat → Bool
  | none => false
  | some n => decide (n ≤ k)

private def placementTable (i : Bank 6) : Fin 9 := ![0,5,6,8,2,3,1,4] i
private def cmpPlace (k : Nat) : Bank 6 ↪ Bank (5+k+2) where
  toFun i := ⟨(placementTable i).val,by have := (placementTable i).isLt; omega⟩
  inj' := by
    have hinj : Function.Injective placementTable := by decide
    intro i j h
    exact hinj (Fin.ext (congrArg (fun x : Bank (5+k+2) => x.val) h))

private def negateOutput {k : Nat} (o : Bank k) : Block k :=
  Block.test (fun tp => tp o == some true)
    ((changeOne o .pop).seq (changeOne o (.push false)))
    ((changeOne o .pop).seq (changeOne o (.push true)))

private theorem negateOutput_run {k : Nat} (i : Bank k) (s : Store k) (b : Bool)
    (h : s i = [b]) : (negateOutput i).Run s 5 (put s i [!b]) := by
  have A := changeOne_run i .pop s
  simp only [h,StackOp.apply,List.tail_cons] at A
  have B := changeOne_run i (.push (!b)) (put s i [])
  simp only [put_here,StackOp.apply,put_again] at B
  have B' := Block.seq_run A B
  cases b
  · apply Block.test_no (s := s) (by simp [tops,h]) B'
  · apply Block.test_yes (s := s) (by simp [tops,h]) B'

private def bigOutput (k : Nat) : Bank (5+k+2) := firstBanks 5 k 1
private def optBank (k : Nat) : Bank (5+k+2) := nextBanks 5 k 1
private def verdict (k : Nat) : Block (5+k+2) :=
  Block.test (fun tp => (tp (optBank k)).isSome)
    ((liftBlock (cmpPlace k) DenseOrder.compare).seq (negateOutput (bigOutput k)))
    (changeOne (bigOutput k) (.push false))

private theorem reproject {k : Nat} (s : Store (5+k+2)) :
    liftStore (cmpPlace k) s (fun i => s (cmpPlace k i)) = s := by
  funext j
  cases e : location (cmpPlace k) j with
  | none => simp [liftStore,e]
  | some i =>
    simp only [liftStore,e,Option.map_some,Option.getD_some]; rw [location_some _ e]

private theorem payload_exists (n : Nat) : (StackHeader.payload n).head?.isSome = true := by
  have hc := StackCanonical.payload_canonical n
  cases h : StackHeader.payload n with
  | nil => rw [h] at hc; contradiction
  | cons a as => rfl

/-- The same physical store contains the decoded budget and output of an arbitrary
optimizer. The sentinel is rejected before doing a natural-number comparison. -/
theorem physical_minimum_compare {k : Nat} (p : Store 5) (q : Store k) (K : Nat) (opt : Option Nat)
    (hk : p 6 = StackHeader.payload K) (clean2 : p 2 = []) (clean3 : p 3 = []) (empty : p 1 = [])
    (answer : q 1 = costWord opt) :
    ∃ t ≤ 2*(StackHeader.payload K).length+9, ∃ z,
      (verdict k).Run (twoStores p q) t z ∧ z (bigOutput k) = [withinBudget K opt] := by
  let s := twoStores p q
  have out : s (bigOutput k) = [] := (twoStores_left ..).trans empty
  have read : s (optBank k) = costWord opt := (twoStores_right ..).trans answer
  cases opt with
  | none =>
    have test : (tops s (optBank k)).isSome = false := by rw [tops,read]; rfl
    have B := changeOne_run (bigOutput k) (.push false) s
    rw [out] at B
    exact ⟨3,by omega,_,Block.test_no test B,put_here ..⟩
  | some n =>
    have test : (tops s (optBank k)).isSome = true := by rw [tops,read]; exact payload_exists n
    let orig := fun i => s (cmpPlace k i)
    obtain ⟨u,hu,A⟩ := DenseOrder.compare_runs orig K n []
    have shape : DenseOrder.compareState orig (StackHeader.payload K) (StackHeader.payload n) [] [] [] = orig := by
      funext i; fin_cases i
      · rfl
      · rfl
      · exact hk.symm
      · exact (show s (optBank k) = StackHeader.payload n from read).symm
      · exact clean2.symm
      · exact clean3.symm
      · exact out.symm
      · rfl
    rw [shape] at A
    have C := liftRun (cmpPlace k) s A
    rw [show liftStore (cmpPlace k) s orig = s from reproject s] at C
    let mid := liftStore (cmpPlace k) s
      (DenseOrder.compareState orig (StackHeader.payload K) (StackHeader.payload n) [] []
        [decide (K < n)])
    have bit : mid (bigOutput k) = [decide (K < n)] := by
      change mid (cmpPlace k 6) = _
      rw [show mid (cmpPlace k 6) = _ from liftStore_at ..]
      rfl
    have D := negateOutput_run (bigOutput k) mid (decide (K<n)) bit
    have inv : (!decide (K<n)) = withinBudget K (some n) := by
      apply Bool.eq_iff_iff.mpr; simp [withinBudget]
    have hu' := min_le_left (StackHeader.payload K).length (StackHeader.payload n).length
    refine ⟨u+5+1,by omega,_,Block.test_yes test (Block.seq_run C D),?_⟩
    rw [put_here,inv]

def thresholdProgram (opt : Program) : Program :=
  .primitive (((runBlocksOnInput budgetLoader (numericMachineBlock opt.flatten)).seq
    (verdict opt.flatten.work)).machine)

theorem threshold_original_word (x : PathInstance) (opt : Program) (out : Option Nat) (t : Nat)
    (run : opt.Runs x.word t (costWord out)) :
    ∃ v ≤ 15*x.word.length+25+t, (thresholdProgram opt).Runs x.word v [withinBudget x.budget out] := by
  obtain ⟨u,hu,L⟩ := run.flatten_execution
  obtain ⟨q,Q,ho⟩ := numericMachineBlock_exec L
  obtain ⟨b,hb,p,P,hs,h2,h3,h1⟩ := budget_from_raw x
  have A := runBlocksOnInput_runs budgetLoader (numericMachineBlock opt.flatten) x.word p q b u P Q
  obtain ⟨h,hh,z,R,result⟩ := physical_minimum_compare p q x.budget out hs h2 h3 h1 ho
  have B := Block.seq_run A R
  have room : (StackHeader.payload x.budget).length ≤ x.word.length := by
    simp only [PathInstance.word,natWord,StackHeader.payload,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil]; omega
  refine ⟨6*x.word.length+2+(b+u)+h,by omega,.primitive ?_⟩
  exact result ▸ B.physical

#print axioms budget_from_raw
#print axioms physical_minimum_compare
#print axioms threshold_original_word
end WidthPaper.Corollaries
