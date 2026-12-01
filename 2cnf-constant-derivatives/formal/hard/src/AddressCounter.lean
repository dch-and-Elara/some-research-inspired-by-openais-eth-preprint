import AddressRankReader

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

def bumpAddressBits : Word → Word
  | [] => []
  | false::rest => true::rest
  | true::rest => false::bumpAddressBits rest

def addressValue : Word → Nat
  | [] => 0
  | a::rest => (if a then 1 else 0)+2*addressValue rest

private def carryDest (j : Bank 12) : Option (Bool → Bool) :=
  if j = 7 then some (fun _ => false) else none

private def stripCarry : Block 12 := scan 0 (fun v => v == some true) carryDest

private def flipCarry : Block 12 :=
  Block.test (nonempty 0) ((changeOne 0 .pop).seq (changeOne 0 (.push true))) Block.skip

def incrementAddress : Block 12 := stripCarry.seq (flipCarry.seq (move 7 0))

private theorem stripCarry_runs (s : Store 12) (n : Nat) (rest : Word)
    (input : s 0 = marks n++rest) (stop : rest.head? ≠ some true) (zero : s 7 = []) :
    stripCarry.Run s (3*n+1) (put (put s 0 rest) 7 (List.replicate n false)) := by
  have h := scan_run (0 : Bank 12) (fun v => v == some true) carryDest s (marks n) rest input
    (by intro b hb; simp [marks] at hb; simp [hb]) (by simp [stop])
  rw [marks_len] at h
  have eq : scanned 0 carryDest s (marks n) rest =
      put (put s 0 rest) 7 (List.replicate n false) := by
    funext j
    by_cases e : j = 0
    · subst j; rfl
    · rw [scanned_other _ _ e]
      by_cases q : j = 7
      · subst j
        simp [carryDest,put,zero,List.map_const',marks_len]
      · simp [carryDest,put,q,e]
  rwa [eq] at h

private theorem splitCarry (w : Word) :
    ∃ n rest, w = marks n++rest ∧ (rest = [] ∨ ∃ bs, rest = false::bs) := by
  induction w with
  | nil => exact ⟨0,[],rfl,Or.inl rfl⟩
  | cons b bs ih =>
    cases b
    · exact ⟨0,false::bs,rfl,Or.inr ⟨bs,rfl⟩⟩
    · obtain ⟨n,rest,form,stop⟩ := ih
      exact ⟨n+1,rest,by rw [← marks_cons,List.cons_append,form],stop⟩

private theorem bump_prefix (n : Nat) (rest : Word) :
    bumpAddressBits (marks n++rest) = List.replicate n false++bumpAddressBits rest := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← marks_cons,List.cons_append,bumpAddressBits,ih,List.replicate_succ,List.cons_append]

theorem incrementAddress_runs (s : Store 12) (w : Word) (src : s 0 = w) (zero : s 7 = []) :
    ∃ t ≤ 6*w.length+8,
      incrementAddress.Run s t (put s 0 (bumpAddressBits w)) := by
  obtain ⟨n,rest,form,stop⟩ := splitCarry w
  have stopMark : rest.head? ≠ some true := by rcases stop with rfl|⟨bs,rfl⟩ <;> simp
  have first := stripCarry_runs s n rest (src.trans form) stopMark zero
  let m := put (put s 0 rest) 7 (List.replicate n false)
  let p := put (put s 0 (bumpAddressBits rest)) 7 (List.replicate n false)
  have mid : ∃ u ≤ 5, flipCarry.Run m u p := by
    rcases stop with rfl | ⟨bs,rfl⟩
    · exact ⟨2,by decide,Block.test_no rfl (Block.skip_run m)⟩
    · let q := put m 0 bs
      have drop := changeOne_run (0 : Bank 12) .pop m
      have push := changeOne_run (0 : Bank 12) (.push true) q
      have eq : put q 0 (StackOp.apply (.push true) (q 0)) = p := by
        funext j
        fin_cases j <;> rfl
      rw [eq] at push
      have drop' : (changeOne 0 .pop).Run m 2 q := drop
      exact ⟨5,le_rfl,Block.test_yes rfl (Block.seq_run drop' push)⟩
  obtain ⟨u,hu,flip⟩ := mid
  have last := move_run (k:=12) 7 0 (by decide) p
  have e₀ : p 0 = bumpAddressBits rest := rfl
  rw [show p 7 = List.replicate n false from rfl,e₀,List.length_replicate,List.reverse_replicate,
    ← bump_prefix,← form] at last
  have fmt : put (put p 7 []) 0 (bumpAddressBits w) = put s 0 (bumpAddressBits w) := by
    funext j
    fin_cases j <;> first | rfl | exact zero.symm
  rw [fmt] at last
  have cap : n ≤ w.length := by
    rw [form,List.length_append,marks_len]
    omega
  exact ⟨3*n+1+(u+(3*n+1)),by omega,Block.seq_run first (Block.seq_run flip last)⟩

theorem addressValue_bound (w : Word) : addressValue w < 2^w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    cases a <;> simp only [List.length_cons,pow_succ,addressValue,if_false,if_true,Bool.false_eq_true] <;> omega

theorem bumpAddressBits_value (w : Word) :
    addressValue (bumpAddressBits w) = (addressValue w+1)%2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have a := addressValue_bound w
    have p : 0 < (2 : Nat)^w.length := pow_pos (by decide) _
    cases b with
    | false =>
      simp only [bumpAddressBits,List.length_cons,pow_succ,addressValue,if_false,if_true,
        Bool.false_eq_true,Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    | true =>
      simp only [bumpAddressBits,List.length_cons,pow_succ,addressValue,if_false,if_true,
        Bool.false_eq_true,Nat.zero_add,ih]
      by_cases full : addressValue w+1 = 2^w.length
      · rw [full,Nat.mod_self]
        have e : 1+2*addressValue w+1 = 2^w.length*2 := by omega
        rw [e,Nat.mod_self,Nat.mul_zero]
      · have less : addressValue w+1 < 2^w.length := by omega
        rw [Nat.mod_eq_of_lt less,Nat.mod_eq_of_lt (by omega)]
        omega

theorem addressValue_testBit (w : Word) (i : Nat) :
    (addressValue w).testBit i = (w[i]?).getD false := by
  induction w generalizing i with
  | nil => simp [addressValue]
  | cons b w ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      change decide (((if b then 1 else 0)+2*addressValue w)%2 = 1) = b
      cases b
      · simp only [Bool.false_eq_true,if_false,Nat.zero_add]
        exact decide_eq_false (by omega)
      · change decide ((1+2*addressValue w)%2 = 1) = true
        exact decide_eq_true (by omega)
    | succ i =>
      rw [Nat.testBit_succ]
      change (((if b then 1 else 0)+2*addressValue w)/2).testBit i = (w[i]?).getD false
      have e : ((if b then 1 else 0)+2*addressValue w)/2 = addressValue w := by
        cases b
        · simp only [Bool.false_eq_true,if_false,Nat.zero_add]
          omega
        · change (1+2*addressValue w)/2 = addressValue w
          omega
      rw [e,ih]

#print axioms addressValue_testBit



#print axioms incrementAddress_runs
#print axioms bumpAddressBits_value

end WidthPaper.ReductionComplete.Normalize

