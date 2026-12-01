import AddressCounter

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo

def advanceAddress : Nat → Word → Word
  | 0, bits => bits
  | n+1, bits => bumpAddressBits (advanceAddress n bits)

theorem bumpAddressBits_length (bits : Word) : (bumpAddressBits bits).length = bits.length := by
  induction bits with
  | nil => rfl
  | cons d ds ih => cases d <;> simp [bumpAddressBits,ih]

theorem advanceAddress_length (n : Nat) (bits : Word) :
    (advanceAddress n bits).length = bits.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advanceAddress,bumpAddressBits_length,ih]

theorem advanceAddress_value (n : Nat) (bits : Word) :
    addressValue (advanceAddress n bits) = (addressValue bits+n)%2^bits.length := by
  induction n with
  | zero => simpa only [advanceAddress,Nat.add_zero] using
      (Nat.mod_eq_of_lt (addressValue_bound bits)).symm
  | succ n ih =>
    rw [advanceAddress,bumpAddressBits_value,advanceAddress_length,ih,Nat.mod_add_mod,Nat.add_assoc]

theorem advanceAddress_zero_get (k n i : Nat) (beforeWrap : n < 2^k) :
    ((advanceAddress n (List.replicate k false))[i]?).getD false = n.testBit i := by
  rw [← addressValue_testBit,advanceAddress_value,List.length_replicate]
  have zero (d : Nat) : addressValue (List.replicate d false) = 0 := by
    induction d with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ,addressValue,Bool.false_eq_true,if_false,ih,Nat.mul_zero,Nat.zero_add]
  rw [zero k,Nat.zero_add,Nat.mod_eq_of_lt beforeWrap]

theorem foldAdvanceAddress (n : Nat) (bits : Word) :
    (List.range n).foldl (fun q _ => bumpAddressBits q) bits = advanceAddress n bits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih]
    rfl

#print axioms advanceAddress_zero_get
#print axioms foldAdvanceAddress

end WidthPaper.ReductionComplete.Normalize

