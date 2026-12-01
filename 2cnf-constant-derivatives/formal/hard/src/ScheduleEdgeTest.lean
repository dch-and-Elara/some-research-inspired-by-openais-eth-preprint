import SchedulePayload
import ScheduleUnaryEqual

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

abbrev EdgeIds := Nat × Nat

def positiveRows (es : List EdgeIds) : Emitter.RawCNF :=
  es.map fun (a,b) => positiveRow a b

def positiveRowsWire (es : List EdgeIds) : Word := numericCNFWire (positiveRows es)

def positiveRow_cons (e : EdgeIds) (es : List EdgeIds) :
    positiveRowsWire (e::es) = numericRowWire (positiveRow e.1 e.2)++positiveRowsWire es := rfl

private def readEdgeHeader : Block 12 :=
  (changeOne 0 .pop).seq (changeOne 0 .pop)

private theorem readEdgeHeader_runs (s : Store 12) (tail : Word)
    (h : s 0 = DenseInput.arityBits 2 ++ tail) :
    readEdgeHeader.Run s 4 (put s 0 tail) := by
  let q := put s 0 (true::tail)
  have hh : DenseInput.arityBits 2 ++ tail = false::true::tail := rfl
  have A := changeOne_run (0 : Bank 12) .pop s
  rw [h,hh] at A
  have B := changeOne_run (0 : Bank 12) .pop q
  simp only [q,put_here,StackOp.apply,List.tail_cons,put_again] at B
  exact Block.seq_run A B

def edgeTestStore (wire : Word) (a b : Nat) (seen : Bool) : Store 12 :=
  fun j => if j = 0 then wire else if j = 4 then marks a else if j = 5 then marks b
    else if j = 8 then (if seen then [true] else []) else []

private def checkEnd (needle : Bank 12) (h : needle.val ∈ ([3,4,5] : List Nat))
    (ne : (3 : Bank 12) ≠ needle) : Block 12 :=
  (loadLiteralAt 2 3).seq ((unaryEqualAt 3 needle (by decide) h ne).seq
    ((clear 3).seq (changeOne 2 .pop)))

private theorem checkEnd_runs (needle : Bank 12) (h : needle.val ∈ ([3,4,5] : List Nat))
    (ne : (3 : Bank 12) ≠ needle) (s : Store 12) (x y : Nat) (tail : Word)
    (input : s 0 = numericLiteralWire (x,true)++tail)
    (value : s needle = marks y) (h₂ : s 2 = []) (h₃ : s 3 = []) (h₇ : s 7 = [])
    (h₁₀ : s 10 = []) (h₁₁ : s 11 = []) :
    ∃ t ≤ 8*x+4*min x y+42,
      (checkEnd needle h ne).Run s t (put (put s 0 tail) 12 (decide (x = y)::s 12)) := by
  have admissible : needle = 4 ∨ needle = 5 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h
    · exact False.elim (ne (Fin.ext h).symm)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  let a := put (put (put s 0 tail) 2 [true]) 3 (marks x)
  have A := loadLiteralAt_runs (2 : Bank 12) 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) s true (marks x) tail input h₇
  simp only [h₂,h₃,List.append_nil,marks_len] at A
  have py : a needle = marks y := by
    rcases admissible with rfl | rfl <;> assumption
  have ten : a 10 = [] := h₁₀
  have eleven : a 11 = [] := h₁₁
  obtain ⟨t,ht,B⟩ := unaryEqualAt_runs 3 needle (by decide) h ne a x y rfl py ten eleven
  let q := put a 12 (decide (x = y)::s 12)
  have C := clear_run (3 : Bank 12) q
  rw [show q 3 = marks x from rfl,marks_len] at C
  let r := put q 3 []
  have D := changeOne_run (2 : Bank 12) .pop r
  have form : put r 2 (StackOp.apply .pop (r 2)) = put (put s 0 tail) 12 (decide (x=y)::s 12) := by
    funext j
    fin_cases j <;> first | rfl | exact h₂.symm | exact h₃.symm
  rw [form] at D
  exact ⟨_,by omega,Block.seq_run A (Block.seq_run B (Block.seq_run C D))⟩

private def markMatch (flags : Word) : Block 12 :=
  if flags == [true,true] then (changeOne 8 .pop).seq (changeOne 8 (.push true)) else Block.skip

def edgeTestStep : Block 12 :=
  readEdgeHeader.seq ((checkEnd 4 (by decide) (by decide)).seq
    ((checkEnd 5 (by decide) (by decide)).seq (branchFlags 12 2 markMatch)))

theorem edgeTestStep_runs (u v a b M : Nat) (tail : Word) (seen : Bool)
    (hu : u ≤ M) (hv : v ≤ M) :
    ∃ t ≤ 24*M+100,
      edgeTestStep.Run (edgeTestStore (numericRowWire (positiveRow u v)++tail) a b seen) t
        (edgeTestStore tail a b (seen || ((u == a) && (v == b)))) := by
  let src := edgeTestStore (numericRowWire (positiveRow u v)++tail) a b seen
  let z := edgeTestStore (numericLiteralWire (u,true)++numericLiteralWire (v,true)++tail) a b seen
  let r := edgeTestStore (numericLiteralWire (v,true)++tail) a b seen
  let s := edgeTestStore tail a b seen
  let p := put r 12 [decide (u=a)]
  let flags := [decide (v=b),decide (u=a)]
  let q := put s 12 flags
  have A := readEdgeHeader_runs src (numericLiteralWire (u,true)++numericLiteralWire (v,true)++tail) (by
    simp only [src,edgeTestStore,if_true,numericRowWire,positiveRow,List.length_cons,List.length_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc])
  have A' : readEdgeHeader.Run src 4 z := by
    have fmt : put src 0 (numericLiteralWire (u,true)++numericLiteralWire (v,true)++tail) = z := by
      funext j
      fin_cases j <;> rfl
    rwa [fmt] at A
  obtain ⟨t,ht,B⟩ := checkEnd_runs 4 (by decide) (by decide) z u a
    (numericLiteralWire (v,true)++tail) (by simp only [z,edgeTestStore,if_true,List.append_assoc]) rfl rfl rfl rfl rfl rfl
  have B' : (checkEnd 4 (by decide) (by decide)).Run z t p := by
    have f : put z 0 (numericLiteralWire (v,true)++tail) = r := by funext j; fin_cases j <;> rfl
    simpa only [f,show z 12 = [] from rfl,p] using B
  obtain ⟨w,hw,C⟩ := checkEnd_runs 5 (by decide) (by decide) p v b tail rfl rfl rfl rfl rfl rfl rfl
  have C' : (checkEnd 5 (by decide) (by decide)).Run p w q := by
    have f : put (put p 0 tail) 12 (decide (v=b)::p 12) = q := by
      funext j
      fin_cases j <;> rfl
    rwa [f] at C
  have off : put q 12 [] = s := by funext j; fin_cases j <;> rfl
  let result := seen || ((u == a) && (v == b))
  have choose : (flags == [true,true]) = ((u == a) && (v == b)) := by
    by_cases e : u = a <;> by_cases h : v = b <;> simp [flags,e,h]
  have D : ∃ j ≤ 4, (markMatch flags).Run s j (edgeTestStore tail a b result) := by
    by_cases h : ((u == a) && (v == b)) = true
    · have yes := choose.trans h
      have goal : result = true := by simp [result,h]
      have one := changeOne_run (8 : Bank 12) .pop s
      have fmt : StackOp.apply .pop (s 8) = [] := by cases seen <;> rfl
      rw [fmt] at one
      have two := changeOne_run (8 : Bank 12) (.push true) (put s 8 [])
      have endForm : put (put s 8 []) 8 (StackOp.apply (.push true) (put s 8 [] 8)) =
          edgeTestStore tail a b true := by funext i; fin_cases i <;> rfl
      rw [endForm] at two
      exact ⟨4,le_rfl,by simpa only [markMatch,yes,if_true,goal] using Block.seq_run one two⟩
    · have no := choose.trans (Bool.eq_false_iff.mpr h)
      have goal : result = seen := by simp [result,Bool.eq_false_iff.mpr h]
      exact ⟨1,by decide,by simpa only [markMatch,no,Bool.false_eq_true,if_false,goal] using Block.skip_run s⟩
  obtain ⟨j,hj,D⟩ := D
  have last := branchFlags_runs 12 flags [] q (edgeTestStore tail a b result)
    (by simp only [q,put_here,List.append_nil]) markMatch j (by simpa only [off] using D)
  have all := Block.seq_run A' (Block.seq_run B' (Block.seq_run C' last))
  have x := Nat.min_le_left u a
  have y := Nat.min_le_left v b
  rw [show flags.length = 2 from rfl] at all
  exact ⟨_,by omega,all⟩

def edgeTest : Block 12 := Block.loop (nonempty 0) edgeTestStep

theorem edgeTest_runs (es : List EdgeIds) (a b M : Nat) (seen : Bool)
    (bounds : ∀ e ∈ es, e.1 ≤ M ∧ e.2 ≤ M) :
    ∃ t ≤ (24*M+101)*es.length+1,
      edgeTest.Run (edgeTestStore (positiveRowsWire es) a b seen) t
        (edgeTestStore [] a b (seen || es.contains (a,b))) := by
  induction es generalizing seen with
  | nil =>
    simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add,List.contains_nil,Bool.or_false] using
      (show ∃ t ≤ 1, edgeTest.Run (edgeTestStore [] a b seen) t (edgeTestStore [] a b seen) from
        ⟨1,le_rfl,Block.loop_done rfl⟩)
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    have h := bounds (u,v) List.mem_cons_self
    obtain ⟨t,ht,A⟩ := edgeTestStep_runs u v a b M (positiveRowsWire es) seen h.1 h.2
    obtain ⟨w,hw,B⟩ := ih (seen || ((u == a) && (v == b)))
      (fun e he => bounds e (List.mem_cons_of_mem _ he))
    rw [positiveRow_cons]
    have test : nonempty 0 (tops (edgeTestStore (numericRowWire (positiveRow u v)++positiveRowsWire es) a b seen)) = true := rfl
    have hEq : ((u == a) && (v == b)) = ((a,b) == (u,v)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,beq_iff_eq,Prod.mk.injEq]
      exact ⟨fun ⟨x,y⟩ => ⟨x.symm,y.symm⟩,fun ⟨x,y⟩ => ⟨x.symm,y.symm⟩⟩
    refine ⟨t+w+1,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · simpa only [edgeTest,hEq,List.contains_cons,Bool.or_assoc] using Block.loop_step test A B

#print axioms edgeTestStep_runs
#print axioms edgeTest_runs

end WidthPaper.ReductionComplete.Normalize
