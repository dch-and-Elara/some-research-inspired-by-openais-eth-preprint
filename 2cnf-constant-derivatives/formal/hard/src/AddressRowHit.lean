import AddressDecodeKeyLiteral
import AddressSlotOrder
import DenseUnaryOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

/-- Scratch banks are fixed. Keep the query in 4/8 and the accumulated
membership bit in 2 while scanning the physical row-key payload in 0. -/
def rowHitState (base : Store 12) (input : Word) (target : RankedLiteral) (found : Bool) :
    Store 12 := fun j =>
  if j = 0 then input else if j = 2 then [found] else if j = 4 then marks target.2
  else if j = 8 then [target.1] else if j ∈ ([3,6,10,11,12] : List (Bank 12)) then []
  else base j

private def recordSameSign : Block 12 :=
  Block.test (fun v => v 6 == v 8)
    ((changeOne 2 .pop).seq (changeOne 2 (.push true))) Block.skip

private def checkComparison (flags : Word) : Block 12 :=
  if flags = [false,false] then recordSameSign else Block.skip

private def scanHitLiteral : Block 12 :=
  decodeKeyLiteral.seq ((compareUnaryAt 3 4 (by decide) (by decide) (by decide)).seq
    ((compareUnaryAt 4 3 (by decide) (by decide) (by decide)).seq
      ((branchFlags 12 2 checkComparison).seq ((clear 3).seq (clear 6)))))

private theorem recordSameSign_runs (s : Store 12) (p q hit : Bool)
    (left : s 6 = [p]) (right : s 8 = [q]) (acc : s 2 = [hit]) :
    ∃ t ≤ 5, recordSameSign.Run s t (put s 2 [hit || (p == q)]) := by
  have h : (tops s 6 == tops s 8) = (p == q) := by simp [tops,left,right]
  cases eq : (p == q)
  · have same : put s 2 [hit || false] = s := by rw [Bool.or_false,← acc,put_same]
    rw [same]
    exact ⟨2,by decide,Block.test_no (h.trans eq) (Block.skip_run s)⟩
  · let m := put s 2 []
    have a : (changeOne 2 .pop).Run s 2 m := by
      simpa only [m,StackOp.apply,acc,List.tail_cons] using changeOne_run 2 .pop s
    have b : (changeOne 2 (.push true)).Run m 2 (put s 2 [true]) := by
      simpa only [m,StackOp.apply,put_here,put_again] using changeOne_run 2 (.push true) m
    rw [Bool.or_true]
    exact ⟨5,le_rfl,Block.test_yes (h.trans eq) (Block.seq_run a b)⟩

private theorem scanHitLiteral_runs (base : Store 12) (l target : RankedLiteral) (suffix : Word)
    (seen : Bool) :
    ∃ t ≤ 10*l.2+50,
      scanHitLiteral.Run (rowHitState base (literalKeyBits l++suffix) target seen) t
        (rowHitState base suffix target (seen || decide (l = target))) := by
  let s := rowHitState base (literalKeyBits l++suffix) target seen
  let q := put (put (put s 0 suffix) 6 [l.1]) 3 (marks l.2)
  have a : decodeKeyLiteral.Run s (3*l.2+8) q := by
    simpa only [q,show s 6 = [] from rfl,show s 3 = [] from rfl,List.append_nil]
      using decodeKeyLiteral_runs s l suffix rfl
  obtain ⟨b,hb,comp₁⟩ := compareUnaryAt_runs 3 4 (by decide) (by decide) (by decide)
    q l.2 target.2 rfl rfl rfl rfl
  let x := put q 12 [decide (l.2 < target.2)]
  obtain ⟨c,hc,comp₂⟩ := compareUnaryAt_runs 4 3 (by decide) (by decide) (by decide)
    x target.2 l.2 rfl rfl rfl rfl
  let flags : Word := [decide (target.2 < l.2),decide (l.2 < target.2)]
  let st := put x 12 flags
  let ans := seen || decide (l = target)
  have tested : ∃ e ≤ 5, (checkComparison flags).Run q e (put q 2 [ans]) := by
    by_cases h : l.2 = target.2
    · have ff : flags = [false,false] := by simp [flags,h]
      have ee : (l.1 == target.1) = decide (l = target) := by
        apply Bool.eq_iff_iff.mpr
        simp [beq_iff_eq,Prod.ext_iff,h]
      obtain ⟨e,he,r⟩ := recordSameSign_runs q l.1 target.1 seen rfl rfl rfl
      rw [ee] at r
      exact ⟨e,he,by simpa only [checkComparison,ff,if_pos rfl,ans] using r⟩
    · have ff : flags ≠ [false,false] := by
        intro eq
        change [decide (target.2 < l.2),decide (l.2 < target.2)] = [false,false] at eq
        have aa : ¬ target.2 < l.2 := of_decide_eq_false (List.cons.inj eq).1
        have bb : ¬ l.2 < target.2 := of_decide_eq_false (List.cons.inj (List.cons.inj eq).2).1
        omega
      have ne : l ≠ target := fun eq => h (congrArg Prod.snd eq)
      have eq : put q 2 [ans] = q := by simp only [ans,decide_eq_false ne,Bool.or_false,← show q 2 = [seen] from rfl,put_same]
      rw [checkComparison,if_neg ff,eq]
      exact ⟨1,by decide,Block.skip_run q⟩
  obtain ⟨e,he,test⟩ := tested
  have clearFlags : put st 12 [] = q := by
    change put (put (put q 12 _) 12 _) 12 [] = q
    simp only [put_again,← show q 12 = [] from rfl,put_same]
  have checked := branchFlags_runs 12 flags [] st (put q 2 [ans]) (by rw [List.append_nil]; rfl)
    checkComparison e (by rw [clearFlags]; exact test)
  let m := put q 2 [ans]
  let p := put m 3 []
  have d := clear_run 3 m
  have f := clear_run 6 p
  rw [show m 3 = marks l.2 from rfl,marks_len] at d
  rw [show p 6 = [l.1] from rfl,List.length_singleton] at f
  have dst : put p 6 [] = rowHitState base suffix target ans := by
    funext j
    fin_cases j <;> rfl
  rw [dst] at f
  have hmin := min_le_left l.2 target.2
  have hmin' := min_le_right target.2 l.2
  exact ⟨3*l.2+8+(b+(c+(6+e+(3*l.2+1+4)))),by omega,
    Block.seq_run a (Block.seq_run comp₁ (Block.seq_run comp₂
      (Block.seq_run checked (Block.seq_run d f))))⟩

def scanRowHits : Block 12 :=
  Block.loop (fun v => v 0 == some true) scanHitLiteral

def queryAddressRow : Block 12 := (changeOne 0 .pop).seq scanRowHits

private theorem scanRowHits_runs (base : Store 12) (cs : List RankedLiteral)
    (target : RankedLiteral) (seen : Bool) (padding : Word) :
    ∃ t ≤ 60*(cs.flatMap literalKeyBits).length+1,
      scanRowHits.Run (rowHitState base (cs.flatMap literalKeyBits++false::padding) target seen) t
        (rowHitState base (false::padding) target (seen || decide (target ∈ cs))) := by
  induction cs generalizing seen with
  | nil =>
    have empty : decide (target ∈ ([] : List RankedLiteral)) = false := by simp
    rw [empty,Bool.or_false]
    exact ⟨1,le_rfl,Block.loop_done rfl⟩
  | cons l ls ih =>
    obtain ⟨a,ha,first⟩ := scanHitLiteral_runs base l target (ls.flatMap literalKeyBits++false::padding) seen
    obtain ⟨b,hb,rest⟩ := ih (seen || decide (l = target))
    have go : (tops (rowHitState base (literalKeyBits l++(ls.flatMap literalKeyBits++false::padding))
        target seen) 0 == some true) = true := by cases l; rfl
    have h := Block.loop_step go first rest
    have eq : ((seen || decide (l = target)) || decide (target ∈ ls)) =
        (seen || decide (target ∈ l::ls)) := by
      by_cases e : l = target <;> simp [List.mem_cons,e,eq_comm (a:=target) (b:=l)]
    rw [eq] at h
    refine ⟨a+b+1,?_,by simpa only [List.flatMap_cons,List.append_assoc] using h⟩
    simp only [List.flatMap_cons,List.length_append,literalKeyBits,List.length_cons,List.length_append,
      List.length_replicate,Nat.mul_add]
    omega

theorem queryAddressRow_runs (base : Store 12) (cs : List RankedLiteral)
    (target : RankedLiteral) (width : Nat) :
    ∃ t ≤ 60*(paddedRowKey width cs).length+3,
      queryAddressRow.Run (rowHitState base (paddedRowKey width cs) target false) t
        (rowHitState base (false::List.replicate (width-(rowKeyBits cs).length) false) target
          (decide (target ∈ cs))) := by
  let pad := List.replicate (width-(rowKeyBits cs).length) false
  let wire := cs.flatMap literalKeyBits++false::pad
  have w : paddedRowKey width cs = true::wire := by
    simp only [paddedRowKey,rowKeyBits,wire,pad,List.cons_append,List.append_assoc,List.nil_append]
  have first : (changeOne 0 .pop).Run (rowHitState base (paddedRowKey width cs) target false) 2
      (rowHitState base wire target false) := by
    have h := changeOne_run (0 : Bank 12) .pop (rowHitState base (paddedRowKey width cs) target false)
    rw [show rowHitState base (paddedRowKey width cs) target false 0 = true::wire from w] at h
    have eq : put (rowHitState base (paddedRowKey width cs) target false) 0 wire =
        rowHitState base wire target false := by funext j; fin_cases j <;> rfl
    simpa only [StackOp.apply,List.tail_cons,eq] using h
  obtain ⟨t,ht,scan⟩ := scanRowHits_runs base cs target false pad
  have len : (cs.flatMap literalKeyBits).length ≤ (paddedRowKey width cs).length := by
    rw [w]
    simp only [wire,List.length_append,List.length_cons]
    omega
  simp only [Bool.false_or] at scan
  exact ⟨2+t,by omega,Block.seq_run first scan⟩

#print axioms queryAddressRow_runs

end WidthPaper.ReductionComplete.Normalize

