import SchedulePullBank
import SchedulePayload
import ScheduleOuterCrownOutput

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

def pathEdgeWire (start count : Nat) : Word :=
  numericCNFWire ((pathPairs start count).map fun (a,b) => positiveRow a b)

private def loadPayload {d : Nat} (start count edges : Bank d) : Block (d+14) :=
  (pullBank count (0 : Bank 12) 9).seq
    ((pullBank start (3 : Bank 12) 9).seq
      ((pullBank start (4 : Bank 12) 9).seq (pullBank edges (8 : Bank 12) 9)))

private def preparePayload : Block 12 := (changeOne 0 .pop).seq (changeOne 4 (.push true))

def appendPathEdges {d : Nat} (start count edges : Bank d) : Block (d+14) :=
  (loadPayload start count edges).seq
    (liftBlock (nextBanks d 12) (preparePayload.seq payloadPath))

theorem appendPathEdges_runs {d : Nat} (s : Store d) (start count edges : Bank d)
    (a n M : Nat) (old : Word) (ha : s start = marks a) (hn : s count = marks n)
    (he : s edges = old) (fit : a+n ≤ M) :
    ∃ t ≤ (24*M+33)*M+18*M+6*old.length+13,
      (appendPathEdges start count edges).Run (twoStores s (fun _ : Bank 12 => [])) t
        (twoStores s (payloadStore 0 (a+(n-1)) ((pathEdgeWire a n).reverse++old))) := by
  let z : Store 12 := fun _ => []
  let q := put z 0 (marks n)
  let r := put q 3 (marks a)
  let v := put r 4 (marks a)
  let w := put v 8 old
  have A := pullBank_runs count (0 : Bank 12) 9 (by decide) s z rfl
  have B := pullBank_runs start (3 : Bank 12) 9 (by decide) s q rfl
  have C := pullBank_runs start (4 : Bank 12) 9 (by decide) s r rfl
  have D := pullBank_runs edges (8 : Bank 12) 9 (by decide) s v rfl
  simp only [ha,hn,he,show z 0 = [] from rfl,show q 3 = [] from rfl,show r 4 = [] from rfl,
    show v 8 = [] from rfl,List.append_nil,marks_len] at A B C D
  have read : (loadPayload start count edges).Run (twoStores s z)
      ((6*n+2)+(6*a+2+((6*a+2)+(6*old.length+2)))) (twoStores s w) :=
    Block.seq_run A (Block.seq_run B (Block.seq_run C D))
  have first := changeOne_run (0 : Bank 12) .pop w
  have tail : (marks n).tail = marks (n-1) := by cases n <;> rfl
  rw [show w 0 = marks n from rfl,show StackOp.apply .pop (marks n) = (marks n).tail from rfl,tail] at first
  let p := put w 0 (marks (n-1))
  have second := changeOne_run (4 : Bank 12) (.push true) p
  have fmt : put p 4 (StackOp.apply (.push true) (p 4)) = payloadStore (n-1) a old := by
    funext k
    fin_cases k <;> rfl
  rw [fmt] at second
  have prepare : preparePayload.Run w (2+2) (payloadStore (n-1) a old) := Block.seq_run first second
  obtain ⟨u,hu,exec⟩ := payloadPath_runs (n-1) a M old (by omega)
  have same : pathPairs a (n-1+1) = pathPairs a n := by
    cases n
    · rfl
    · rw [Nat.succ_sub_one]
  rw [same] at exec
  have time := Nat.mul_le_mul_left (24*M+33) (show n-1 ≤ M by omega)
  exact ⟨_,by omega,Block.seq_run read (lift_next_run s (Block.seq_run prepare exec))⟩

def outerEdgeWire (start top count : Nat) : Word :=
  numericCNFWire ((outerEdges start top count).map fun e => [e.1,e.2])

private def outerRowBank := firstBanks 12 2
private def outerFuelBank := nextBanks 12 2

def appendOuterEdges {d : Nat} (start top count edges : Bank d) : Block (d+18) :=
  let tmp := outerRowBank 7
  (pullBank top (outerRowBank 4) tmp).seq
    ((pullBank start (outerRowBank 5) tmp).seq
      ((pullBank edges (outerRowBank 8) tmp).seq
        ((pullBank top (outerFuelBank 0) tmp).seq
          ((pullBank count (outerFuelBank 1) tmp).seq
            (liftBlock (nextBanks d 16) outerCrownBlock)))))

theorem appendOuterEdges_runs {d : Nat} (s : Store d) (start top count edges : Bank d)
    (a b n M : Nat) (old : Word) (ha : s start = marks a) (hb : s top = marks b)
    (hn : s count = marks n) (he : s edges = old) (fit : max (b+n) (a+n) ≤ M) :
    ∃ t ≤ ((28*M+75)*M+12)*M+24*M+6*old.length+11,
      (appendOuterEdges start top count edges).Run (twoStores s (fun _ : Bank 16 => [])) t
        (twoStores s (outerCrownStore a b 0 n ((outerEdgeWire a b n).reverse++old))) := by
  let l := outerRowBank
  let r := outerFuelBank
  let z : Store 16 := fun _ => []
  let q := put z (l 4) (marks b)
  let u := put q (l 5) (marks a)
  let v := put u (l 8) old
  let x := put v (r 0) (marks b)
  have A := pullBank_runs top (l 4) (l 7) (by decide) s z rfl
  have B := pullBank_runs start (l 5) (l 7) (by decide) s q rfl
  have C := pullBank_runs edges (l 8) (l 7) (by decide) s u rfl
  have D := pullBank_runs top (r 0) (l 7) (by decide) s v rfl
  have E := pullBank_runs count (r 1) (l 7) (by decide) s x rfl
  simp only [ha,hb,hn,he,show z (l 4) = [] from rfl,show q (l 5) = [] from rfl,
    show u (l 8) = [] from rfl,show v (r 0) = [] from rfl,show x (r 1) = [] from rfl,
    List.append_nil,marks_len] at A B C D E
  have fmt : put x (r 1) (marks n) = outerCrownStore a b n 0 old := by
    funext k
    fin_cases k <;> simp only [outerCrownStore,Nat.add_zero] <;> rfl
  rw [fmt] at E
  obtain ⟨t,ht,F⟩ := outerCrownExact_runs a b n M old fit
  have h := max_le_iff.mp fit
  exact ⟨_,by omega,Block.seq_run A (Block.seq_run B (Block.seq_run C (Block.seq_run D
    (Block.seq_run E (lift_next_run s F)))))⟩

#print axioms appendPathEdges_runs
#print axioms appendOuterEdges_runs

end WidthPaper.ReductionComplete.Normalize
