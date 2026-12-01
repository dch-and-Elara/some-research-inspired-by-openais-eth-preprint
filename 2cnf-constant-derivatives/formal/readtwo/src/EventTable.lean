import PhysicalScheduler
import RegisterMove

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
set_option autoImplicit false
set_option maxHeartbeats 3000000

def ones (n : Nat) : Code := List.replicate n (fun pc _ => (pc+1,writes [(events,.push true)]))
def hit (row : Nat) (t : Top) := rowHit row leftSign leftAnchor leftTip t ||
      rowHit row rightSign rightAnchor rightTip t
def rowsCode (rs : List Nat) := rs.flatMap fun i => branch (hit i) (ones (2^i)) []
def weight (f : Nat → Bool) (rs : List Nat) := (rs.map fun i => if f i then 2^i else 0).sum
def rowBudget (rs : List Nat) := (rs.map fun i => 2^i+2).sum

private theorem push_ones (n : Nat) (r : Bank Word) :
    Exec (ones n) r n (set r events (List.replicate n true++r events)) := by
  induction n generalizing r with
  | zero => simpa [ones,StackBlocks.set] using exe_nil r
  | succ n ih =>
    let s := set r events (true::r events)
    have step : Exec (push events true) r 1 s := push_spec r _ _
    have tail := ih s
    have eq : set s events (List.replicate n true++s events) =
        set r events (List.replicate (n+1) true++r events) := by
      simp only [s,StackBlocks.set,Function.update_idem,Function.update_self]
      rw [List.replicate_add,List.append_assoc]
      rfl
    rw [eq] at tail
    change Exec (push events true++ones n) r (n+1) _
    simpa only [Nat.add_comm 1 n] using exe_append step tail

theorem small_code (n : Nat) (r : Bank Word) :
    Exec (emitSmall n) r (n+1) (set r events ((false::List.replicate n true)++r events)) := by
  have finish := push_spec (set r events (List.replicate n true++r events)) events false
  simp only [StackBlocks.set,Function.update_self,Function.update_idem,List.cons_append] at finish ⊢
  exact exe_append (push_ones n r) finish

@[simp] private theorem sameHit (i : Nat) (r : Bank Word) (o : Word) :
    hit i (tops (set r events o)) = hit i (tops r) := by rfl

private theorem row_codes (rs : List Nat) (r : Bank Word) :
    ∃ t ≤ rowBudget rs, Exec (rowsCode rs) r t
      (set r events (List.replicate (weight (fun i => hit i (tops r)) rs) true++r events)) := by
  induction rs generalizing r with
  | nil => exact ⟨0,by rfl,by simpa [weight,StackBlocks.set] using exe_nil r⟩
  | cons i rs ih =>
    by_cases bit : hit i (tops r) = true
    · let u := List.replicate (2^i) true++r events
      let s := set r events u
      have first := exe_yes (hit i) (ones (2^i)) [] bit (push_ones (2^i) r)
      obtain ⟨t,ht,tail⟩ := ih s
      have h : (fun j => hit j (tops s)) = (fun j => hit j (tops r)) := by rfl
      rw [h] at tail
      refine ⟨1+2^i+1+t,by simp only [rowBudget,List.map_cons,List.sum_cons] at ht ⊢; omega,?_⟩
      have post : set s events (List.replicate (weight (fun j => hit j (tops r)) rs) true++s events) =
            set r events (List.replicate (weight (fun j => hit j (tops r)) (i::rs)) true++r events) := by
        simp only [s,StackBlocks.set,Function.update_idem,Function.update_self,weight,List.map_cons,List.sum_cons,bit,if_true,u]
        rw [Nat.add_comm (2^i),List.replicate_add,List.append_assoc]
      rw [post] at tail
      exact exe_append first tail
    · obtain ⟨t,ht,tail⟩ := ih r
      refine ⟨1+0+t,by have hn := Nat.zero_le (2^i); simp only [rowBudget,List.map_cons,List.sum_cons] at ht ⊢; omega,?_⟩
      simp only [weight,List.map_cons,List.sum_cons,if_neg bit,Nat.zero_add] at tail ⊢
      exact exe_append (exe_no _ _ _ (Bool.eq_false_iff.mpr bit) (exe_nil r)) tail

def frameTable (r : Bank Word) : Table := fun row => hit (StackKey.rowNumber row).val (tops r)

private theorem pack_weight (r : Bank Word) :
    (packTable (frameTable r)).val = weight (fun i => hit i (tops r)) (List.range 8) := by
  let f := fun i => hit i (tops r)
  have id (i : Fin 8) : StackKey.rowNumber (rowAt i) = i := by fin_cases i <;> rfl
  change (List.finRange 8).foldr (fun i acc => Nat.bit (f (StackKey.rowNumber (rowAt i)).val) acc) 0 = _
  simp only [id]
  change _ = weight f (List.range 8)
  rw [show List.finRange 8 = ([0,1,2,3,4,5,6,7] : List (Fin 8)) by decide,
    show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.foldr_cons,List.foldr_nil,weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  change Nat.bit (f 0) (Nat.bit (f 1) (Nat.bit (f 2) (Nat.bit (f 3) (Nat.bit (f 4)
    (Nat.bit (f 5) (Nat.bit (f 6) (Nat.bit (f 7) 0))))))) = _
  have repr (b : Bool) (n : Nat) : Nat.bit b n = 2*n+b.toNat := by cases b <;> rfl
  have term (b : Bool) (n : Nat) : (if b = true then n else 0) = n*b.toNat := by cases b <;> simp
  simp only [repr,term]
  norm_num
  omega

/-- The exact scheduled clause-writing block computes its mask from the
physical registers, including empty clauses and both signs. -/
theorem table_code (r : Bank Word) :
    ∃ t ≤ 278, Exec emitTable r t
      (set r events ((codeWord (eventNumber (.clause (frameTable r)))).reverse++r events)) := by
  obtain ⟨t,ht,run⟩ := row_codes (List.range 8) r
  let n := weight (fun i => hit i (tops r)) (List.range 8)
  let s := set r events (List.replicate n true++r events)
  have post := small_code 6 s
  have eq : set s events ((false::List.replicate 6 true)++s events) =
      set r events ((codeWord (eventNumber (.clause (frameTable r)))).reverse++r events) := by
    simp only [s,StackBlocks.set,Function.update_idem,Function.update_self,codeWord,eventNumber,pack_weight,List.reverse_append,
      List.reverse_replicate,List.reverse_singleton,List.cons_append,List.nil_append]
    simp only [n,Nat.add_comm _ 6,List.replicate_add,List.append_assoc]
  rw [eq] at post
  have lim : rowBudget (List.range 8) = 271 := by decide
  exact ⟨t+7,by omega,exe_append run post⟩

#print axioms table_code
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
