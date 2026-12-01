import ScheduleSignedDegree
import SignedPorts

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

open private WidthPaper.ReductionComplete.Normalize.countDegreeStep
  WidthPaper.ReductionComplete.Normalize.countDegreeStep_runs from ScheduleSignedDegree

private def prefixDegreeScan := firstBanks 14 0
private def prefixDegreeFuel := nextBanks 14 0
private def degreeInput : Bank 14 := firstBanks 12 0 0
private def onlyFuel (n : Nat) : Store 0 := fun j => if j = 0 then marks n else []

def prefixDegreeStore (wire : Word) (i acc n : Nat) : Store 16 :=
  twoStores (degreeStore wire i acc) (onlyFuel n)

private def degreeHasNext (v : Tops 16) : Bool :=
  nonempty (prefixDegreeScan degreeInput) v && nonempty (prefixDegreeFuel 0) v

private def degreePrefixStep : Block 16 :=
  (liftBlock prefixDegreeScan WidthPaper.ReductionComplete.Normalize.countDegreeStep).seq
    (changeOne (prefixDegreeFuel 0) .pop)

def countDegreePrefix : Block 16 := Block.loop degreeHasNext degreePrefixStep

private theorem degreeHasNext_eq (F : Emitter.RawCNF) (i acc n : Nat) :
    degreeHasNext (tops (prefixDegreeStore (numericCNFWire F) i acc n)) =
      (!F.isEmpty && n != 0) := by
  simp only [degreeHasNext,nonempty,tops,prefixDegreeStore,prefixDegreeScan,prefixDegreeFuel,
    twoStores_left,twoStores_right,degreeStore,degreeInput]
  cases F <;> cases n <;> rfl

/-- Count incident edges in a physically enforced prefix. Unread
records remain on the stack. This is the local rank operation once
the graph is in host order. -/
theorem countDegreePrefix_runs (F : Emitter.RawCNF) (i M acc n : Nat)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (inside : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (needle : i ≤ M) :
    ∃ t ≤ (36*M+170)*min n F.length+1,
      countDegreePrefix.Run (prefixDegreeStore (numericCNFWire F) i acc n) t
        (prefixDegreeStore (numericCNFWire (F.drop n)) i
          (acc+((F.take n).filter (rowHits i)).length) (n-F.length)) := by
  induction F generalizing acc n with
  | nil =>
    have done : degreeHasNext (tops (prefixDegreeStore (numericCNFWire []) i acc n)) = false := by
      rw [degreeHasNext_eq]
      rfl
    simpa only [List.length_nil,List.drop_nil,List.take_nil,List.filter_nil,Nat.min_zero,
      Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.sub_zero] using
      (show ∃ t ≤ 1, countDegreePrefix.Run (prefixDegreeStore (numericCNFWire []) i acc n) t
        (prefixDegreeStore (numericCNFWire []) i acc n) from ⟨1,le_rfl,Block.loop_done done⟩)
  | cons row F ih =>
    cases n with
    | zero =>
      have done : degreeHasNext (tops (prefixDegreeStore (numericCNFWire (row::F)) i acc 0)) = false := by
        rw [degreeHasNext_eq]
        rfl
      simpa only [List.drop_zero,List.take_zero,List.filter_nil,List.length_nil,Nat.zero_min,Nat.mul_zero,
        Nat.zero_add,Nat.add_zero,Nat.zero_sub] using
        (show ∃ t ≤ 1, countDegreePrefix.Run (prefixDegreeStore (numericCNFWire (row::F)) i acc 0) t
          (prefixDegreeStore (numericCNFWire (row::F)) i acc 0) from ⟨1,le_rfl,Block.loop_done done⟩)
    | succ n =>
      obtain ⟨u,hu,A⟩ := WidthPaper.ReductionComplete.Normalize.countDegreeStep_runs row
        (numericCNFWire F) i M acc (short row List.mem_cons_self) (inside row List.mem_cons_self) needle
      let a := acc+(rowHits i row).toNat
      let s := degreeStore (numericCNFWire F) i a
      let f := onlyFuel (n+1)
      have pop := changeOne_run (prefixDegreeFuel 0) .pop (twoStores s f)
      have eq : put f 0 (StackOp.apply .pop (f 0)) = onlyFuel n := by
        funext j
        fin_cases j <;> rfl
      simp only [prefixDegreeFuel,twoStores_right,twoStores_put_next,eq] at pop
      obtain ⟨v,hv,B⟩ := ih a n (fun r h => short r (List.mem_cons_of_mem _ h))
        (fun r h => inside r (List.mem_cons_of_mem _ h))
      have go : degreeHasNext (tops (prefixDegreeStore (numericCNFWire (row::F)) i acc (n+1))) = true := by
        rw [degreeHasNext_eq]
        rfl
      have count : a+((F.take n).filter (rowHits i)).length =
          acc+(((row::F).take (n+1)).filter (rowHits i)).length := by
        cases h : rowHits i row
        · simp [a,h]
        · simp [a,h]
          omega
      have A' : degreePrefixStep.Run (prefixDegreeStore (numericCNFWire (row::F)) i acc (n+1)) (u+2)
          (prefixDegreeStore (numericCNFWire F) i a n) :=
        Block.seq_run (lift_first_run f A) pop
      have all := Block.loop_step go A' B
      refine ⟨u+2+v+1,?_,?_⟩
      · rw [List.length_cons,Nat.succ_min_succ,Nat.mul_succ]
        omega
      · simpa only [countDegreePrefix,List.drop_succ_cons,count,List.length_cons,
          Nat.succ_sub_succ_eq_sub] using all

private def signedOldRows (E : List (Nat × Nat)) : Emitter.RawCNF :=
  E.map fun (u,v) => [(u,true),(v,true)]

theorem degreeCount_exact (E : List (Nat × Nat)) (i : Nat)
    (simple : ∀ e ∈ E, e.1 ≠ e.2) :
    ((signedOldRows E).filter (rowHits i)).length = SignedLift.degree E i := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    have good := simple e List.mem_cons_self
    have tail := ih (fun x hx => simple x (List.mem_cons_of_mem _ hx))
    rcases e with ⟨x,y⟩
    change x ≠ y at good
    by_cases a : x = i <;> by_cases b : y = i
    · exact (good (a.trans b.symm)).elim
    all_goals
      simp only [signedOldRows,SignedLift.degree,SignedLift.visits] at tail
      simp [signedOldRows,SignedLift.degree,SignedLift.visits,rowHits,a,b,tail]

private theorem visits_take_even (E : List (Nat × Nat)) (i : Nat) :
    (SignedLift.visits E).take (2*i) = SignedLift.visits (E.take i) := by
  induction E generalizing i with
  | nil => simp [SignedLift.visits]
  | cons e E ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rcases e with ⟨x,y⟩
      have h : 2*(i+1) = (2*i+1)+1 := by omega
      simp only [h,SignedLift.visits,List.flatMap_cons,List.cons_append,List.nil_append,
        List.take_succ_cons]
      exact congrArg (fun q => (x,false)::(y,true)::q) (ih i)

open private WidthPaper.SignedLift.visit_at WidthPaper.SignedLift.length_visits from SignedPorts in
theorem signedRankPrefix_exact (E : List (Nat × Nat)) (j : Fin E.length) (side : Bool)
    (simple : ∀ e ∈ E, e.1 ≠ e.2) :
    let v := if side then E[j].2 else E[j].1
    (((signedOldRows E).take j.val).filter (rowHits v)).length = SignedLift.rankAt E j side := by
  dsimp only
  have rows : (signedOldRows E).take j.val = signedOldRows (E.take j.val) := List.map_take.symm
  rw [rows,degreeCount_exact (E.take j.val) _
    (fun e h => simple e (List.mem_of_mem_take h))]
  let v := if side then E[j].2 else E[j].1
  change SignedLift.degree (E.take j.val) v =
    SignedLift.rank (SignedLift.visits E) (2*j.val+side.toNat) v
  unfold SignedLift.rank SignedLift.degree
  rw [← visits_take_even]
  cases side
  · rfl
  · have full := WidthPaper.SignedLift.visit_at E j false
    have inside : 2*j.val < (SignedLift.visits E).length := by
      rw [WidthPaper.SignedLift.length_visits]
      have := j.isLt
      omega
    have point : (SignedLift.visits E)[2*j.val].1 = E[j].1 :=
      congrArg Prod.fst full
    have noHit : (SignedLift.visits E)[2*j.val].1 ≠ v := by
      rw [point]
      exact simple E[j] (List.getElem_mem j.isLt)
    change _ = ((SignedLift.visits E).take (2*j.val+1)).countP (fun x => decide (x.1 = v))
    rw [List.take_succ_eq_append_getElem inside,List.countP_append]
    simp [noHit]

#print axioms countDegreePrefix_runs
#print axioms degreeCount_exact
#print axioms signedRankPrefix_exact

end WidthPaper.ReductionComplete.Normalize

