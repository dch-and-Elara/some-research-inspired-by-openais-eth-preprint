import SignedEventMember
import SignedSnapshotEmit
import AddressPolyBound

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize.DenseBagScan

open FinalHard.Blocks StackWire ReadTwo

/-- The complete ordered bags retained at physical ticks in [a,a+n).
An event tape may be unsorted and may contain duplicated records. -/
def rows (xs : List NumericInterval) (es : List Nat) (a : Nat) : Nat → List (List Nat)
  | 0 => []
  | n+1 => if a ∈ es then activeIds xs a :: rows xs es (a+1) n else rows xs es (a+1) n

def bodyStore (I E : Word) (ec i fuel : Nat) (out : Word) (bc : Nat) (flag : Word) : Store 8 :=
  fun j => if j=0 then I else if j=1 then E else if j=2 then marks ec else if j=3 then marks i
    else if j=4 then marks fuel else if j=5 then out else if j=6 then marks bc else if j=7 then flag else []

def framed (s : Store 8) : Store 36 := twoStores s (emptyStore 26)

private abbrev left := firstBanks 8 26

private theorem repad (s : Store 8) :
    @twoStores 22 12 (twoStores s (emptyStore 12)) (emptyStore 12) = framed s := by
  funext j
  by_cases h : j.val < 8+2
  · have h' : j.val < 22+2 := by omega
    simp [framed,twoStores,h,h']
  · by_cases h' : j.val < 22+2 <;> simp [framed,twoStores,h,h',emptyStore]

theorem snapshotBytes (xs : List NumericInterval) (t : Nat) :
    (vertexRecords (activeIds xs t)).length ≤ (intervalTable xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have old : (intervalTable (r::rs)).length = (scalarRecord (.inr r.id)).length +
        (scalarRecord (.inr r.enterAt)).length + (scalarRecord (.inr r.stopAt)).length +
        (intervalTable rs).length := by
      simp only [intervalTable,List.flatMap_cons,List.length_append,NumericInterval.word,intervalRecord]
    rw [old]
    by_cases h : r.active t = true
    · have hR : activeIds (r::rs) t = r.id::activeIds rs t := by simp [activeIds,h]
      have sw : vertexRecords (r.id::activeIds rs t) =
          scalarRecord (.inr r.id) ++ vertexRecords (activeIds rs t) := rfl
      rw [hR,sw,List.length_append]; omega
    · have hR : activeIds (r::rs) t = activeIds rs t := by simp [activeIds,h]
      rw [hR]; omega

def stepBudget (U : Nat) : Nat :=
  eventMemberBudget U U U U + intervalBagBudget U U U U U U + 13

theorem stepBudget_poly : StepPolynomial stepBudget := by
  let c := StepPolynomial.constant
  let n := StepPolynomial.identity
  let member := ((c 49).mul (((((c 9).mul n).add (c 3)).add (((c 6).mul (n.add n)).add (c 5))).add
    (((((c 9).mul n).add (c 42)).mul n).add (c 1)))).add (c 17)
  let less := ((c 49).mul (((c 8).mul (n.add n)).add (c 18))).add (c 17)
  let ints := (((c 2).mul less).add ((c 40).mul n)).add (c 80)
  let front := ((((c 9).mul n).add (c 3)).add (((c 6).mul n).add (c 2))).add
    (((ints.add (c 1)).mul n).add (c 1))
  let back := (((c 8).mul n).add (c 6)).add (((c 6).mul n).add (c 2))
  let bag := ((c 91).mul (front.add back)).add (c 31)
  exact (member.add bag).add (c 13)

private def memberPad : Block 36 := liftBlock (firstBanks 22 12) (eventMemberAfter (d:=8) 1 2 3 7)
private def recordBag : Block 36 := (intervalBagAfter (d:=8) 0 3 5).seq
  (liftBlock left ((changeOne 6 (.push true)).seq (changeOne 7 .pop)))
private def maybeBag : Block 36 := Block.test (nonempty (left 7)) recordBag Block.skip
private def advance : Block 36 := liftBlock left ((changeOne 3 (.push true)).seq (changeOne 4 .pop))
def tickStep : Block 36 := memberPad.seq (maybeBag.seq advance)

private theorem countDone (I E : Word) (ec i f : Nat) (o : Word) (c : Nat) :
    ((changeOne 6 (.push true)).seq (changeOne 7 .pop)).Run
      (bodyStore I E ec i f o c [true]) 4 (bodyStore I E ec i f o (c+1) []) := by
  let s := bodyStore I E ec i f o c [true]
  let q := bodyStore I E ec i f o (c+1) [true]
  have A := changeOne_run (6 : Bank 8) (.push true) s
  have B := changeOne_run (7 : Bank 8) .pop q
  have a : put s 6 (StackOp.apply (.push true) (s 6)) = q := by funext j; fin_cases j <;> rfl
  have b : put q 7 (StackOp.apply .pop (q 7)) = bodyStore I E ec i f o (c+1) [] := by funext j; fin_cases j <;> rfl
  exact Block.seq_run (a ▸ A) (b ▸ B)

private theorem advance_runs (I E : Word) (ec i f : Nat) (o : Word) (c : Nat) :
    advance.Run (framed (bodyStore I E ec i (f+1) o c [])) 4
      (framed (bodyStore I E ec (i+1) f o c [])) := by
  let s := bodyStore I E ec i (f+1) o c []
  let q := bodyStore I E ec (i+1) (f+1) o c []
  have A := changeOne_run (3 : Bank 8) (.push true) s
  have B := changeOne_run (4 : Bank 8) .pop q
  have a : put s 3 (StackOp.apply (.push true) (s 3)) = q := by funext j; fin_cases j <;> rfl
  have b : put q 4 (StackOp.apply .pop (q 4)) = bodyStore I E ec (i+1) f o c [] := by
    funext j; fin_cases j <;> rfl
  exact lift_first_run (emptyStore 26) (Block.seq_run (a ▸ A) (b ▸ B))

private theorem memberPad_runs (xs : List NumericInterval) (es : List Nat) (i f U : Nat) (o : Word) (c : Nat)
    (eb : ∀ e ∈ es, e ≤ U) :
    let I := (intervalTable xs).reverse
    let E := (vertexRecords es).reverse
    ∃ t ≤ eventMemberBudget (vertexRecords es).length es.length i U,
      memberPad.Run (framed (bodyStore I E es.length i f o c [])) t
        (framed (bodyStore I E es.length i f o c (marks (decide (i∈es)).toNat))) := by
  let I := (intervalTable xs).reverse
  let E := (vertexRecords es).reverse
  let s := bodyStore I E es.length i f o c []
  obtain ⟨t,ht,R⟩ := eventMemberAfter_runs s 1 2 3 7 es i U rfl rfl rfl eb
  have eq : put s 7 (marks (decide (i∈es)).toNat++s 7) =
      bodyStore I E es.length i f o c (marks (decide (i∈es)).toNat) := by
    rw [show s 7=[] from rfl,List.append_nil]
    funext j; fin_cases j <;> rfl
  rw [eq] at R
  have m := @lift_first_run 22 12 _ _ _ _ (emptyStore 12) R
  rw [repad,repad] at m
  exact ⟨t,ht,m⟩

set_option maxHeartbeats 1800000 in
theorem tickStep_runs (xs : List NumericInterval) (es : List Nat) (i f U : Nat) (o : Word) (c : Nat)
    (ib : ∀ r ∈ xs, r.id ≤ U ∧ r.enterAt ≤ U ∧ r.stopAt ≤ U)
    (eb : ∀ e ∈ es, e ≤ U) (iB : i ≤ U) (ilen : (intervalTable xs).length ≤ U)
    (elen : (vertexRecords es).length ≤ U) (xc : xs.length ≤ U) (ec : es.length ≤ U) :
    let I := (intervalTable xs).reverse
    let E := (vertexRecords es).reverse
    let piece := if i∈es then [activeIds xs i] else []
    ∃ t ≤ stepBudget U,
      tickStep.Run (framed (bodyStore I E es.length i (f+1) o c [])) t
        (framed (bodyStore I E es.length (i+1) f ((bagTable piece).reverse++o) (c+piece.length) [])) := by
  let I := (intervalTable xs).reverse
  let E := (vertexRecords es).reverse
  let ids := activeIds xs i
  obtain ⟨t,ht,M⟩ := memberPad_runs xs es i (f+1) U o c eb
  have leM : t ≤ eventMemberBudget U U U U := ht.trans (by unfold eventMemberBudget; gcongr)
  by_cases mem : i∈es
  · rw [show marks (decide (i∈es)).toNat = [true] by simp [mem]; rfl] at M
    let s := bodyStore I E es.length i (f+1) o c [true]
    obtain ⟨v,hv,B⟩ := intervalBagAfter_runs s 0 3 5 xs i U rfl rfl iB ib
    let o' := (bagRecord ids).reverse++o
    have eq : put s 5 ((bagRecord (activeIds xs i)).reverse++s 5) =
        bodyStore I E es.length i (f+1) o' c [true] := by funext j; fin_cases j <;> rfl
    rw [eq] at B
    have W := Block.seq_run B (lift_first_run (emptyStore 26) (countDone I E es.length i (f+1) o' c))
    have gate : nonempty (left 7) (tops (framed s)) = true := rfl
    have F := Block.test_yes (no:=Block.skip) gate W
    have A := advance_runs I E es.length i f o' (c+1)
    have ran := Block.seq_run M (Block.seq_run F A)
    have xsz : ids.length ≤ U := by
      change ((xs.filter _).map _).length ≤ U
      rw [List.length_map]; exact (List.length_filter_le ..).trans xc
    have psz : (vertexRecords ids).length ≤ U := (snapshotBytes xs i).trans ilen
    have leB : v ≤ intervalBagBudget U U U U U U := hv.trans (by
      unfold intervalBagBudget; change (vertexRecords (activeIds xs i)).length ≤ U at psz
      change (activeIds xs i).length ≤ U at xsz
      gcongr)
    have one : bagTable [activeIds xs i] = bagRecord (activeIds xs i) := List.append_nil _
    exact ⟨t+(v+4+1+4),by unfold stepBudget; omega,by
      simpa only [tickStep,maybeBag,recordBag,mem,if_true,one,List.length_cons,List.length_nil] using ran⟩
  · rw [show marks (decide (i∈es)).toNat = [] by simp [mem]] at M
    let s := bodyStore I E es.length i (f+1) o c []
    have gate : nonempty (left 7) (tops (framed s)) = false := rfl
    have F := Block.test_no (yes:=recordBag) gate (Block.skip_run (framed s))
    have ran := Block.seq_run M (Block.seq_run F (advance_runs I E es.length i f o c))
    refine ⟨t+(2+4),by unfold stepBudget; omega,?_⟩
    simpa only [tickStep,maybeBag,mem,if_false,show bagTable []=[] from rfl,List.reverse_nil,
      List.nil_append,List.length_nil,Nat.add_zero] using ran

#print axioms tickStep_runs
#print axioms stepBudget_poly

end WidthPaper.ReductionComplete.Normalize.DenseBagScan