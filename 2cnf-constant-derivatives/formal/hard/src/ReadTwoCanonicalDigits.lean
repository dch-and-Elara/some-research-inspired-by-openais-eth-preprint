import ReadTwoStackHeader

namespace WidthPaper.ReadTwo.StackCanonical

set_option autoImplicit false

/-- A numeral is the one-bit zero, or starts with a one. -/
def canonical (ds : Word) : Bool :=
  match ds with
  | [false] => true
  | true::_ => true
  | _ => false

private theorem readDigits_offset (a b : Nat) (ds : Word) :
    readDigits (a+b) ds = a*2^ds.length + readDigits b ds := by
  induction ds generalizing a b with
  | nil => simp [readDigits]
  | cons bit tail ih =>
    change readDigits (2*(a+b)+bitNat bit) tail =
      a*2^(tail.length+1) + readDigits (2*b+bitNat bit) tail
    rw [show 2*(a+b)+bitNat bit = 2*a+(2*b+bitNat bit) by omega, ih, pow_succ]
    ring

theorem readDigits_cons (b : Bool) (ds : Word) :
    readDigits 0 (b::ds) = bitNat b * 2^ds.length + readDigits 0 ds := by
  simp only [readDigits,List.foldl_cons,Nat.mul_zero,Nat.zero_add]
  simpa only [Nat.add_zero] using readDigits_offset (bitNat b) 0 ds

theorem readDigits_append (a : Nat) (ds tail : Word) :
    readDigits a (ds++tail) = readDigits (readDigits a ds) tail := by
  simp [readDigits, List.foldl_append]

theorem readDigits_lt (ds : Word) : readDigits 0 ds < 2^ds.length := by
  induction ds with
  | nil => decide
  | cons b bs ih =>
    rw [readDigits_cons, List.length_cons, pow_succ]
    cases b <;> simp [bitNat] <;> omega

private theorem core_shape (fuel n : Nat) (acc : List Char) (h : n < fuel) :
    let ds := (Nat.toDigitsCore 2 fuel n acc).map (· == '1')
    ∃ lead : Word,
      ds = lead ++ acc.map (· == '1') ∧
      (if n = 0 then lead = [false] else ∃ tail, lead = true::tail) := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ fuel ih =>
    by_cases hn : n / 2 = 0
    · have hn' : n < 2 := by omega
      have hm : n = 0 ∨ n = 1 := by omega
      rcases hm with rfl | rfl
      · exact ⟨[false],by rfl,by rfl⟩
      · exact ⟨[true],by rfl,⟨[],rfl⟩⟩
    · obtain ⟨pre,hpre,hshape⟩ := ih (n/2) (Nat.digitChar (n%2)::acc) (by omega)
      simp only [hn,if_false] at hshape
      have nz : n ≠ 0 := by omega
      obtain ⟨tail,ht⟩ := hshape
      refine ⟨pre++[Nat.digitChar (n%2) == '1'],?_,?_⟩
      · simp only [Nat.toDigitsCore,hn,if_false]
        simpa only [List.map_cons,List.append_assoc,List.singleton_append] using hpre
      · simp only [nz,if_false]
        exact ⟨tail++[Nat.digitChar (n%2) == '1'],by rw [ht]; rfl⟩

theorem payload_canonical (n : Nat) : canonical (StackHeader.payload n) = true := by
  obtain ⟨pre,h,shape⟩ := core_shape (n+1) n [] (by omega)
  have e : StackHeader.payload n = pre := by
    simpa [StackHeader.payload,Nat.toDigits] using h
  rw [e]
  by_cases nz : n = 0
  · simp [nz] at shape
    simp [shape,canonical]
  · obtain ⟨tail,ht⟩ := by simpa [nz] using shape
    rw [ht]
    cases tail <;> rfl

private theorem canonical_cases {ds : Word} (h : canonical ds = true) :
    ds = [false] ∨ ∃ t, ds = true::t := by
  cases ds with
  | nil => contradiction
  | cons b t =>
    cases b with
    | false => cases t with
      | nil => exact .inl rfl
      | cons a as => contradiction
    | true => exact .inr ⟨t,rfl⟩

private theorem equal_length_unique (a b : Word) (hl : a.length = b.length)
    (h : readDigits 0 a = readDigits 0 b) : a = b := by
  induction a generalizing b with
  | nil => simpa using hl.symm
  | cons u as ih =>
    cases b with
    | nil => simp at hl
    | cons v bs =>
      have hd : as.length = bs.length := by simpa using hl
      rw [readDigits_cons,readDigits_cons,hd] at h
      have aBound := readDigits_lt as
      have bBound := readDigits_lt bs
      rw [hd] at aBound
      have uv : u = v := by cases u <;> cases v <;> simp [bitNat] at h ⊢ <;> omega
      subst v
      have eq : readDigits 0 as = readDigits 0 bs := by omega
      simp [ih bs hd eq]

theorem canonical_unique {a b : Word} (ha : canonical a = true) (hb : canonical b = true)
    (hv : readDigits 0 a = readDigits 0 b) : a = b := by
  rcases canonical_cases ha with rfl | ⟨as,rfl⟩
  · rcases canonical_cases hb with rfl | ⟨bs,rfl⟩
    · rfl
    · simp only [readDigits_cons] at hv
      have pos : 0 < 2^bs.length := Nat.two_pow_pos _
      change 0 = 1*2^bs.length + _ at hv
      omega
  · rcases canonical_cases hb with rfl | ⟨bs,rfl⟩
    · simp only [readDigits_cons] at hv
      have pos : 0 < 2^as.length := Nat.two_pow_pos _
      change 1*2^as.length + _ = 0 at hv
      omega
    · have equalLen : as.length = bs.length := by
        have h0 := readDigits_lt (true::as)
        have h1 := readDigits_lt (true::bs)
        have lo0 : 2^as.length ≤ readDigits 0 (true::as) := by rw [readDigits_cons]; simp [bitNat]
        have lo1 : 2^bs.length ≤ readDigits 0 (true::bs) := by rw [readDigits_cons]; simp [bitNat]
        simp only [List.length_cons] at h0 h1
        by_contra hne
        rcases lt_or_gt_of_ne hne with lt | gt
        · have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) (show as.length+1 ≤ bs.length by omega)
          omega
        · have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) (show bs.length+1 ≤ as.length by omega)
          omega
      exact equal_length_unique _ _ (by simp [equalLen]) hv

theorem canonical_payload_iff (ds : Word) :
    canonical ds = true ↔ ds = StackHeader.payload (readDigits 0 ds) := by
  constructor
  · intro h
    apply canonical_unique h (payload_canonical _)
    exact (toDigits_read _).symm
  · intro h
    nth_rw 1 [h]
    exact payload_canonical _

#print axioms canonical_payload_iff
end WidthPaper.ReadTwo.StackCanonical
