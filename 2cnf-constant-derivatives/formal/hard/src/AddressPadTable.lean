import AddressPadRows
import AddressFillCount
import DenseBridgeBanks

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private abbrev rowsBank := firstBanks 12 12
private abbrev planBank := nextBanks 12 12

def completedWidthBank : Bank 26 := planBank 2

def completeAddressRows : Block 26 :=
  (liftBlock rowsBank retainReverseRows).seq
    ((move (rowsBank 1) (planBank 0)).seq
      ((liftBlock planBank planCapacity).seq
        ((liftBlock planBank unusedAddressCount).seq
          ((move (planBank 3) (rowsBank 4)).seq
            ((liftBlock rowsBank repeatAddressRow).seq (move (rowsBank 8) (rowsBank 1)))))))

def extendAddressRows (rows : List Word) : List Word :=
  rows++List.replicate (2^Nat.clog 2 rows.length-rows.length) (rows.getLastD [])

def padAddressCost (L : Nat) : Nat := 100*(L+1)*(L+1)

theorem completeAddressRows_frame_runs (rows : List Word) :
    ∃ t ≤ padAddressCost (taggedRows rows).length, ∃ z,
      completeAddressRows.Run (completeAddressRows.machine.initial (taggedRows rows)).stack t z ∧
        z 1 = taggedRows (extendAddressRows rows) ∧
        z completedWidthBank = marks (Nat.clog 2 rows.length) := by
  let W := taggedRows rows
  let L := W.length
  let n := rows.length
  let k := Nat.clog 2 n
  let P := 2^k
  let rem := P-n
  let last := rows.getLastD []
  let blank : Store 12 := fun _ => []
  have length_le (ws : List Word) :
      ws.length ≤ (taggedRows ws).length ∧ ∀ w ∈ ws, w.length ≤ (taggedRows ws).length := by
    induction ws with
    | nil => exact ⟨le_rfl,by simp⟩
    | cons w ws ih =>
      have len : (taggedRows (w::ws)).length = 2*w.length+1+(taggedRows ws).length := by
        simp only [taggedRows,List.flatMap_cons,List.length_append,field_length]
      refine ⟨?_,?_⟩
      · simp only [List.length_cons,len]
        have := ih.1
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | other
        · omega
        · have z := ih.2 x other
          omega
  have rn : n ≤ L := (length_le rows).1
  have rl : last.length ≤ L := by
    have h : last ∈ ([] : Word)::rows := List.getLastD_mem_cons
    rcases List.mem_cons.mp h with e | mem
    · simp [e]
    · exact (length_le rows).2 _ mem
  have kk : k ≤ n+1 := by
    change Nat.clog 2 n ≤ n+1
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by have h : n+1 < 2^(n+1) := Nat.lt_two_pow_self; omega)
  have PP : P ≤ 2*n+1 := by
    by_cases hn : n = 0
    · change 2^Nat.clog 2 n ≤ 2*n+1
      simp [hn]
    · have w : k ≤ Nat.log 2 n+1 :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) n).le
      have lower := Nat.pow_log_le_self 2 hn
      have hi := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) w
      rw [pow_succ] at hi
      change 2^k ≤ 2*n+1
      omega
  obtain ⟨a,ha,inspect⟩ := retainReverseRows_runs rows L (length_le rows).2
  have begin := lift_first_run blank inspect
  have lowInit : (retainReverseRows.machine.initial W).stack = addressInspection W [] [] 0 := by
    funext j
    fin_cases j <;> rfl
  change (liftBlock rowsBank retainReverseRows).Run
    (twoStores (addressInspection W [] [] 0) blank) a
    (twoStores (addressInspection [] W.reverse last n) blank) at begin
  rw [← lowInit,twoStores_initial retainReverseRows completeAddressRows W] at begin
  let table := addressInspection [] W.reverse last 0
  have countMove := move_run (rowsBank 1) (planBank 0)
    (bank_groups_disjoint _ _).symm (twoStores (addressInspection [] W.reverse last n) blank)
  simp only [twoStores_left,twoStores_right,twoStores_put_first,twoStores_put_next,
    show addressInspection [] W.reverse last n 1 = marks n from rfl,
    show blank 0 = [] from rfl,marks_rev,marks_len,List.append_nil] at countMove
  have x : put (addressInspection [] W.reverse last n) 1 [] = table := by
    funext j
    fin_cases j <;> rfl
  have y : put blank 0 (marks n) = countInput n := by
    funext j
    fin_cases j <;> rfl
  rw [x,y] at countMove
  obtain ⟨b,hb,planning⟩ := planCapacity_runs n
  have plan := lift_next_run table planning
  have shrink := lift_next_run table (powerAddressCount_runs n)
  let done := put (put (capacityStore n k [false]) 3 (marks rem)) 4 []
  let ready := paddingState table last W.reverse rem
  have transfer := move_run (planBank 3) (rowsBank 4)
    (bank_groups_disjoint _ _) (twoStores table done)
  have eq₄ : put table 4 (marks rem) = ready := by
    funext j
    fin_cases j <;> rfl
  simp only [twoStores_left,twoStores_right,twoStores_put_first,twoStores_put_next,
    show done 3 = marks rem from rfl,show table 4 = [] from rfl,marks_len,marks_rev,List.append_nil,eq₄] at transfer
  let q := put done 3 []
  let Padded := taggedRows (extendAddressRows rows)
  let acc := paddingState table last ((taggedRows (List.replicate rem last)).reverse++W.reverse) 0
  have fill := lift_first_run q (repeatAddressRow_runs table last W.reverse rem)
  have wire : acc 8 = Padded.reverse := by
    change (taggedRows (List.replicate rem last)).reverse++W.reverse = Padded.reverse
    simp only [Padded,extendAddressRows,taggedRows,List.flatMap_append,List.reverse_append,n,k,P,rem,last,W]
  have serialize := move_run (rowsBank 8) (rowsBank 1) (by decide) (twoStores acc q)
  simp only [twoStores_left,twoStores_put_first,wire,show acc 1 = [] from rfl,
    List.length_reverse,List.reverse_reverse,List.append_nil] at serialize
  have run := Block.seq_run begin (Block.seq_run countMove (Block.seq_run plan
    (Block.seq_run shrink (Block.seq_run transfer (Block.seq_run fill serialize)))))
  have finish : twoStores (put (put acc 8 []) 1 Padded) q 1 = Padded := by
    change twoStores (put (put acc 8 []) 1 Padded) q (rowsBank 1) = Padded
    simp only [twoStores_left,put_here]
  have extra (ls : List Word) :
      (taggedRows (ls++List.replicate rem last)).length =
        (taggedRows ls).length+rem*(2*last.length+1) := by
    have copies (m : Nat) : (taggedRows (List.replicate m last)).length = m*(2*last.length+1) := by
      induction m with
      | zero => simp [taggedRows]
      | succ m ih =>
        rw [List.replicate_succ,Nat.succ_mul,← ih]
        simp only [taggedRows,List.flatMap_cons,List.length_append,field_length,Nat.add_comm]
    simp only [taggedRows,List.flatMap_append,List.length_append]
    exact congrArg ((taggedRows ls).length + ·) (copies rem)
  have remB : rem ≤ L+1 := by dsimp only [rem]; omega
  have polynomialB : (8*last.length+7)*rem ≤ (8*L+7)*(L+1) := by gcongr
  have polynomialC : rem*(2*last.length+1) ≤ (L+1)*(2*L+1) := by gcongr
  have polynomialA : (8*L+7)*n ≤ (8*L+7)*L := Nat.mul_le_mul_left _ rn
  have bBound : (9*(2*n+1)+2*n+21)*k ≤ (9*(2*L+1)+2*L+21)*(L+1) := by
    have w : k ≤ L+1 := by omega
    gcongr
  have padLen : Padded.length ≤ L+(L+1)*(2*L+1) := by
    rw [show Padded.length = L+rem*(2*last.length+1) from extra rows]
    exact Nat.add_le_add_left polynomialC L
  let t := a+(3*n+1+(b+(5*n+1+(3*rem+1+
    ((8*last.length+7)*rem+1+(3*Padded.length+1))))))
  refine ⟨t,?_,twoStores (put (put acc 8 []) 1 Padded) q,run,finish,?_⟩
  · change t ≤ padAddressCost L
    change a ≤ 6*L+2+(8*L+7)*n+1 at ha
    change b ≤ (9*(2*n+1)+2*n+21)*k+5*n+17+2 at hb
    dsimp only [t,padAddressCost]
    nlinarith
  · change twoStores (put (put acc 8 []) 1 Padded) q (planBank 2) = marks k
    rw [twoStores_right]
    rfl

theorem completeAddressRows_runs (rows : List Word) :
    ∃ t ≤ padAddressCost (taggedRows rows).length,
      completeAddressRows.machine.Runs (completeAddressRows.machine.initial (taggedRows rows)) t
        (taggedRows (extendAddressRows rows)) := by
  obtain ⟨t,ht,z,run,w,_⟩ := completeAddressRows_frame_runs rows
  exact ⟨t,ht,w ▸ run.physical⟩

#print axioms completeAddressRows_frame_runs
#print axioms completeAddressRows_runs

end WidthPaper.ReductionComplete.Normalize

