import SignedEdgeTape
import ScheduleSignedRankWire
import ScheduleSignedCopies
import ScheduleTransport

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private abbrev L := firstBanks 12 14
private abbrev R := nextBanks 12 14
private abbrev Di : Bank 14 := firstBanks 12 0 0
private abbrev Dv : Bank 14 := firstBanks 12 0 4
private abbrev Ds : Bank 14 := firstBanks 12 0 7
private abbrev Dn : Bank 14 := nextBanks 12 0 0
private abbrev emptyProbe : Store 14 := fun _ => []

def maxDegreeControl (wire : Word) (fuel largest candidate : Nat) : Store 12 :=
  fun j => if j=0 then marks fuel else if j=1 then wire
    else if j=3 then marks largest else if j=4 then marks candidate else []

def maxDegreeStore (wire : Word) (fuel largest : Nat) : Store 28 :=
  twoStores (maxDegreeControl wire fuel largest 0) emptyProbe

private def chooseDegree (v : Tops 12) : Bool := v 12 == some true

private def compareDegree : Block 12 :=
  compareUnaryAt 3 4 (by decide) (by decide) (by decide)

private def updateDegree : Block 12 :=
  compareDegree.seq
    ((Block.test chooseDegree (assignBank 4 3 9) Block.skip).seq
      ((changeOne 12 .pop).seq (clear 4)))

private theorem updateDegree_runs (wire : Word) (fuel a b M : Nat)
    (ha : a ≤ M) (hb : b ≤ M) :
    ∃ t ≤ 14*M+20, updateDegree.Run (maxDegreeControl wire fuel a b) t
      (maxDegreeControl wire fuel (max a b) 0) := by
  let s := maxDegreeControl wire fuel a b
  let flag := decide (a < b)
  obtain ⟨u,hu,A⟩ := compareUnaryAt_runs 3 4 (by decide) (by decide) (by decide) s a b rfl rfl rfl rfl
  change compareDegree.Run s u (put s 12 (flag::s 12)) at A
  have f : chooseDegree (tops (put s 12 (flag::s 12))) = flag := by
    change (((put s 12 (flag::s 12)) 12).head? == some true) = flag
    rw [put_here]
    cases flag <;> rfl
  let q := maxDegreeControl wire fuel (max a b) b
  have update : ∃ v ≤ 9*M+4,
      (Block.test chooseDegree (assignBank 4 3 9) Block.skip).Run
        (put s 12 (flag::s 12)) v (put q 12 (flag::s 12)) := by
    by_cases ord : a < b
    · have e : flag = true := decide_eq_true ord
      have B := assignBank_runs (4 : Bank 12) 3 9 (by decide) (by decide) (by decide)
        (put s 12 (flag::s 12)) rfl
      have fmt : put (put s 12 (flag::s 12)) 3 ((put s 12 (flag::s 12)) 4) =
          put q 12 (flag::s 12) := by
        dsimp only [q]
        rw [max_eq_right ord.le]
        funext j
        fin_cases j <;> rfl
      rw [fmt] at B
      have y : (put s 12 (flag::s 12)) 3 = marks a := rfl
      have z : (put s 12 (flag::s 12)) 4 = marks b := rfl
      rw [y,z,marks_len,marks_len] at B
      exact ⟨3*a+1+(6*b+2)+1,by omega,Block.test_yes (f.trans e) B⟩
    · have e : flag = false := decide_eq_false ord
      have qeq : q = s := by dsimp only [q,s]; rw [max_eq_left (Nat.le_of_not_gt ord)]
      rw [qeq]
      exact ⟨2,by omega,Block.test_no (f.trans e) (Block.skip_run _)⟩
  obtain ⟨v,hv,B⟩ := update
  have C := changeOne_run (12 : Bank 12) .pop (put q 12 (flag::s 12))
  have eq : put q 12 (s 12) = q := by
    funext j
    fin_cases j <;> rfl
  simp only [put_here,StackOp.apply,List.tail_cons,put_again,eq] at C
  have D := clear_run (4 : Bank 12) q
  have final : put q 4 [] = maxDegreeControl wire fuel (max a b) 0 := by
    funext j
    fin_cases j <;> rfl
  rw [final,show q 4 = marks b from rfl,marks_len] at D
  exact ⟨u+(v+(2+(3*b+1))),by have lim := Nat.min_le_left a b; omega,
    Block.seq_run A (Block.seq_run B (Block.seq_run C D))⟩

private def degreeSweepStep : Block 28 :=
  (changeOne (L 0) .pop).seq
    ((pullBank (1 : Bank 12) Di Ds).seq
      ((pullBank (0 : Bank 12) Dv Ds).seq
        ((liftBlock R countDegreeBlock).seq
          ((move (R Dn) (L 4)).seq
            ((clear (R Dv)).seq (liftBlock L updateDegree))))))

def degreeSweepRate (bytes rows M : Nat) : Nat :=
  6*bytes+30*M+(36*M+168)*rows+40

private theorem degreeSweepStep_runs (F : Emitter.RawCNF) (n a M : Nat)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (inside : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M)
    (cap : n ≤ M ∧ a ≤ M ∧ F.length ≤ M) :
    ∃ t ≤ degreeSweepRate (numericCNFWire F).length F.length M,
      degreeSweepStep.Run (maxDegreeStore (numericCNFWire F) (n+1) a) t
        (maxDegreeStore (numericCNFWire F) n (max a (F.filter (rowHits n)).length)) := by
  let wire := numericCNFWire F
  let c := maxDegreeControl wire n a 0
  let c₁ := maxDegreeControl wire (n+1) a 0
  let d := degreeStore wire n 0
  let e := put emptyProbe Di wire
  let k := (F.filter (rowHits n)).length
  let r := degreeStore [] n k
  have pop := changeOne_run (L 0) .pop (twoStores c₁ emptyProbe)
  have ePop : put c₁ 0 (marks n) = c := by
    funext j
    fin_cases j <;> rfl
  simp only [twoStores_left,twoStores_put_first,show c₁ 0 = true::marks n from rfl,
    StackOp.apply,List.tail_cons,ePop] at pop
  have A := pullBank_runs (1 : Bank 12) Di Ds (by decide) c emptyProbe rfl
  simp only [show c 1 = wire from rfl,show emptyProbe Di = [] from rfl,List.append_nil] at A
  have B := pullBank_runs (0 : Bank 12) Dv Ds (by decide) c e rfl
  have fmt : put e Dv (marks n) = d := by
    funext j
    fin_cases j <;> rfl
  simp only [show c 0 = marks n from rfl,show e Dv = [] from rfl,List.append_nil,marks_len,fmt] at B
  obtain ⟨v,hv,C⟩ := countDegreeBlock_runs F n M 0 short inside cap.1
  rw [Nat.zero_add] at C
  have mv := move_run (R Dn) (L 4) (bank_groups_disjoint _ _) (twoStores c r)
  have clearCount : put r Dn [] = degreeStore [] n 0 := by
    funext j
    fin_cases j <;> rfl
  have fmtRead : put c 4 (marks k) = maxDegreeControl wire n a k := by
    funext j
    fin_cases j <;> rfl
  simp only [twoStores_left,twoStores_right,twoStores_put_first,twoStores_put_next,
    show r Dn = marks k from rfl,marks_rev,marks_len,show c 4 = [] from rfl,List.append_nil,
    clearCount,fmtRead] at mv
  let c₂ := maxDegreeControl wire n a k
  let s₂ := degreeStore [] n 0
  have erase := clear_run (R Dv) (twoStores c₂ s₂)
  have finish : put s₂ Dv [] = emptyProbe := by
    funext j
    fin_cases j <;> rfl
  simp only [twoStores_right,twoStores_put_next,show s₂ Dv = marks n from rfl,marks_len,finish] at erase
  have hk : k ≤ M := List.length_filter_le _ _ |>.trans cap.2.2
  obtain ⟨u,hu,D⟩ := updateDegree_runs wire n a k M cap.2.1 hk
  refine ⟨2+((6*wire.length+2)+((6*n+2)+(v+((3*k+1)+((3*n+1)+u))))),?_,?_⟩
  · change _ ≤ 6*wire.length+30*M+(36*M+168)*F.length+40
    change v ≤ (36*M+168)*F.length+1 at hv
    obtain ⟨_,_,_⟩ := cap
    omega
  · exact Block.seq_run pop (Block.seq_run A (Block.seq_run B (Block.seq_run
      (lift_next_run c C) (Block.seq_run mv (Block.seq_run erase (lift_first_run emptyProbe D))))))

def degreeSweep (F : Emitter.RawCNF) : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => degreeSweep F n (max a (F.filter (rowHits n)).length)

theorem degreeSweep_le_iff (F : Emitter.RawCNF) (n a bound : Nat) :
    degreeSweep F n a ≤ bound ↔ a ≤ bound ∧ ∀ i < n, (F.filter (rowHits i)).length ≤ bound := by
  induction n generalizing a with
  | zero => simp [degreeSweep]
  | succ n ih =>
    rw [degreeSweep,ih,max_le_iff]
    constructor
    · rintro ⟨⟨ha,h₀⟩,h⟩
      refine ⟨ha,fun i hi => ?_⟩
      by_cases e : i = n
      · exact e.symm ▸ h₀
      · exact h i (by omega)
    · rintro ⟨ha,h⟩
      exact ⟨⟨ha,h n (by omega)⟩,fun i hi => h i (by omega)⟩

def maxDegreeBlock : Block 28 := Block.loop (nonempty (L 0)) degreeSweepStep

/-- The machine scans all actual edge records once per vertex, computing the
maximum on the physical bank before the existing copy-count producer. -/
theorem maxDegreeBlock_runs (F : Emitter.RawCNF) (n a M : Nat)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (inside : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M)
    (cap : n ≤ M ∧ a ≤ M ∧ F.length ≤ M) :
    ∃ t ≤ (degreeSweepRate (numericCNFWire F).length F.length M+1)*n+1,
      maxDegreeBlock.Run (maxDegreeStore (numericCNFWire F) n a) t
        (maxDegreeStore (numericCNFWire F) 0 (degreeSweep F n a)) := by
  induction n generalizing a with
  | zero =>
    have done : nonempty (L 0) (tops (maxDegreeStore (numericCNFWire F) 0 a)) = false := rfl
    exact ⟨1,by simp,Block.loop_done done⟩
  | succ n ih =>
    obtain ⟨u,hu,A⟩ := degreeSweepStep_runs F n a M short inside
      ⟨(Nat.le_succ n).trans cap.1,cap.2⟩
    have count : (F.filter (rowHits n)).length ≤ M := (List.length_filter_le _ _).trans cap.2.2
    obtain ⟨v,hv,B⟩ := ih _ ⟨(Nat.le_succ n).trans cap.1,max_le cap.2.1 count,cap.2.2⟩
    have go : nonempty (L 0) (tops (maxDegreeStore (numericCNFWire F) (n+1) a)) = true := rfl
    exact ⟨u+v+1,by rw [Nat.mul_succ]; omega,Block.loop_step go A B⟩

private theorem numericDegree_eq {N : Nat} (es : List (Fin N × Fin N)) (i : Fin N) :
    SignedLift.degree (es.map fun e => (e.1.val,e.2.val)) i.val = SignedLift.degree es i := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    change SignedLift.degree ((u.val,v.val)::es.map (fun e => (e.1.val,e.2.val))) i.val = _
    simp only [SignedLift.degree,SignedLift.visits,List.flatMap_cons,List.cons_append,
      List.nil_append,List.countP_cons,Fin.val_inj] at ih ⊢
    rw [ih]

theorem exactMaximumOfRows {N : Nat} (es : List (Fin N × Fin N))
    (loopless : ∀ e ∈ es, e.1 ≠ e.2) :
    degreeSweep (positiveRows (es.map fun e => (e.1.val,e.2.val))) N 0 = SignedLift.maxDegree es := by
  have count : ∀ i : Fin N,
        ((positiveRows (es.map fun e => (e.1.val,e.2.val))).filter (rowHits i.val)).length =
          SignedLift.degree es i := by
      intro i
      let edges := es.map fun e => (e.1.val,e.2.val)
      have hloop : ∀ e ∈ edges, e.1 ≠ e.2 := by
        intro e he eq
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
        exact loopless p hp (Fin.ext eq)
      exact (degreeCount_exact edges i.val hloop).trans (numericDegree_eq es i)
  refine le_antisymm ((degreeSweep_le_iff ..).mpr ⟨Nat.zero_le _,fun i hi => ?_⟩) ?_
  · rw [count ⟨i,hi⟩]
    exact SignedLift.degree_le_max _ _
  · apply Finset.sup_le
    intro i _
    exact (count i).symm.trans_le (((degreeSweep_le_iff ..).mp le_rfl).2 i.val i.isLt)

#print axioms updateDegree_runs
#print axioms maxDegreeBlock_runs
#print axioms exactMaximumOfRows

end WidthPaper.ReductionComplete.Normalize
