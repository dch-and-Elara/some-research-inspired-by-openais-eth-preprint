import AddressRankReader

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

/-- This accumulator writes a bit while consuming one place in a
unary width counter. The two banks are fixed in the row encoder. -/
def chargeBit (b : Bool) : Block 12 :=
  Block.atom fun _ j => if j = 10 then .pop else if j = 7 then .push b else .keep

theorem chargeBit_runs (b : Bool) (s : Store 12) :
    (chargeBit b).Run s 2 (put (put s 10 (s 10).tail) 7 (b::s 7)) := by
  have r := Block.atom_run (k:=12)
    (fun _ j => if j = 10 then .pop else if j = 7 then .push b else .keep) s
  have e : update (fun j => if j = 10 then .pop else if j = 7 then .push b else .keep) s =
      put (put s 10 (s 10).tail) 7 (b::s 7) := by
    funext j
    by_cases h : j = 10 <;> by_cases k : j = 7 <;>
      simp_all [update,put,StackOp.apply]
  exact e ▸ r

def chargeScanStep (src : Bank 12) (b : Bool) : Block 12 :=
  Block.atom fun _ j => if j = src ∨ j = 10 then .pop else if j = 7 then .push b else .keep

def chargeScan (src : Bank 12) (b : Bool) : Block 12 :=
  Block.loop (nonempty src) (chargeScanStep src b)

private theorem chargeScanStep_runs (src : Bank 12) (a : src ≠ 10) (b : src ≠ 7)
    (flag : Bool) (s : Store 12) :
    (chargeScanStep src flag).Run s 2
      (put (put (put s src (s src).tail) 10 (s 10).tail) 7 (flag::s 7)) := by
  have r := Block.atom_run (k:=12)
    (fun _ j => if j = src ∨ j = 10 then .pop else if j = 7 then .push flag else .keep) s
  have e : update (fun j => if j = src ∨ j = 10 then .pop else if j = 7 then .push flag else .keep) s =
      put (put (put s src (s src).tail) 10 (s 10).tail) 7 (flag::s 7) := by
    funext j
    by_cases h : j = src <;> by_cases k : j = 10 <;> by_cases m : j = 7 <;>
      simp_all [update,put,StackOp.apply]
  exact e ▸ r

theorem chargeScan_runs (src : Bank 12) (a : src ≠ 10) (b : src ≠ 7) (flag : Bool)
    (s : Store 12) (bits : Word) (input : s src = bits) :
    (chargeScan src flag).Run s (3*bits.length+1)
      (put (put (put s src []) 10 ((s 10).drop bits.length)) 7
        (List.replicate bits.length flag ++ s 7)) := by
  induction bits generalizing s with
  | nil =>
    have step := Block.loop_done (B:=chargeScanStep src flag)
      (show nonempty src (tops s) = false by simp [nonempty,tops,input])
    have empty : put s src [] = s := by rw [← input,put_same]
    simpa only [List.length_nil,List.drop_zero,List.replicate_zero,List.nil_append,
      empty,put_same,Nat.mul_zero,Nat.zero_add,chargeScan] using step
  | cons x xs ih =>
    let m := put (put (put s src xs) 10 ((s 10).tail)) 7 (flag::s 7)
    have md : m src = xs := by simp [m,put,a,b]
    have step := chargeScanStep_runs src a b flag s
    rw [input,List.tail_cons] at step
    have loop := ih m md
    have more : nonempty src (tops s) = true := by simp [nonempty,tops,input]
    have joined := Block.loop_step more step loop
    have h₁₀ : m 10 = (s 10).tail := by simp [m,put]
    have h₇ : m 7 = flag::s 7 := put_here ..
    rw [h₁₀,h₇] at joined
    have final :
        put (put (put m src []) 10 ((s 10).tail.drop xs.length))
          7 (List.replicate xs.length flag ++ flag::s 7) =
        put (put (put s src []) 10 ((s 10).drop (x::xs).length))
          7 (List.replicate (x::xs).length flag ++ s 7) := by
      have bitsEq : List.replicate xs.length flag ++ flag::s 7 =
          List.replicate (x::xs).length flag ++ s 7 := by
        rw [show flag::s 7 = [flag]++s 7 from rfl,← List.append_assoc]
        rw [← List.replicate_one (a:=flag),← List.replicate_add,List.length_cons]
      rw [bitsEq]
      have drop : (s 10).tail.drop xs.length = (s 10).drop (x::xs).length := by
        cases s 10 <;> simp
      rw [drop]
      funext j
      by_cases z : j = 7 <;> by_cases y : j = 10 <;> by_cases w : j = src <;>
        simp_all [m,put]
    rw [final] at joined
    have len : 2+(3*xs.length+1)+1 = 3*(x::xs).length+1 := by simp; omega
    rwa [len] at joined

#print axioms chargeBit_runs
#print axioms chargeScan_runs

end WidthPaper.ReductionComplete.Normalize

