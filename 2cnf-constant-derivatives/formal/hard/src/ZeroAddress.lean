import AddressEndpoint

namespace CNFCompiler

open Finset Crown CrownCompose
open scoped BigOperators

abbrev AddrVars (I Y : Type*) := (I × Bool) ⊕ Y
abbrev ZeroVars (I Y : Type*) := AddrVars I Y ⊕ Unit

variable {I Y : Type*} [Fintype I] [Fintype Y] [DecidableEq I] [DecidableEq Y]

def pick (α : I → Bool) : Finset (AddrVars I Y) :=
  (ClauseAddress.choice α).disjSum ∅

def pureSelectors (S : Finset (AddrVars I Y)) : Bit :=
  ∑ α : I → Bool, delta (pick α) S

def selectorPair (i : I) : Finset (ZeroVars I Y) :=
  {Sum.inl (Sum.inl (i,true)), Sum.inl (Sum.inl (i,false))}

def zeroGuard (i : I) : Finset (ZeroVars I Y) := univ \ selectorPair i

noncomputable def zeroCoeff (clauses : ClauseAddress.AddressedClauses I Y) : ANF (ZeroVars I Y) :=
  fun S => push Function.Embedding.inl
    (fun T => ClauseAddress.coeff clauses T + pureSelectors T) S +
      ∑ i, delta (zeroGuard i) S

noncomputable def addressZero (clauses : ClauseAddress.AddressedClauses I Y) : Finset (ZeroVars I Y) → Bit :=
  eval (zeroCoeff clauses)

omit [Fintype Y] in
private theorem eval_pureSelectors (U : Finset (AddrVars I Y)) :
    eval (pureSelectors (I := I) (Y := Y)) U =
      ∏ i : I, ((if (i,true) ∈ U.toLeft then 1 else 0) +
        (if (i,false) ∈ U.toLeft then 1 else 0) : Bit) := by
  classical
  have hx (α : I → Bool) : eval (delta (pick α)) U =
      ∏ i, (if (i, α i) ∈ U.toLeft then 1 else 0 : Bit) := by
    rw [eval_delta, Fintype.prod_boole]
    unfold bit
    congr 1
    apply propext
    rw [pick, disjSum_subset]
    constructor
    · intro h i
      exact h.1 ((ClauseAddress.mem_choice _ _ _).mpr rfl)
    · intro h
      refine ⟨?_, empty_subset _⟩
      rintro ⟨i,b⟩ hb
      have hb' := (ClauseAddress.mem_choice _ _ _).mp hb
      simpa only [hb'] using h i
  unfold eval pureSelectors
  rw [sum_comm]
  calc
    _ = ∑ α : I → Bool, ∏ i, (if (i,α i) ∈ U.toLeft then 1 else 0 : Bit) :=
      sum_congr rfl fun α _ => hx α
    _ = _ := by
      rw [← Fintype.prod_sum (fun i t => if (i,t) ∈ U.toLeft then (1 : Bit) else 0)]
      apply prod_congr rfl
      intro i _
      exact Fintype.sum_bool (fun b => if (i,b) ∈ U.toLeft then (1 : Bit) else 0)

/-- Actual zero source truth is the unsatisfied product plus the near-full guards. -/
theorem addressZero_formula (clauses : ClauseAddress.AddressedClauses I Y)
    (U : Finset (ZeroVars I Y)) :
    addressZero clauses U =
      (∏ i, ((if (i,true) ∈ U.toLeft.toLeft then 1 else 0) *
              ClauseAddress.g clauses i true U.toLeft.toRight +
             (if (i,false) ∈ U.toLeft.toLeft then 1 else 0) *
              ClauseAddress.g clauses i false U.toLeft.toRight)) +
      ∑ i, @bit (zeroGuard i ⊆ U) (Classical.propDecidable _) := by
  classical
  have hs : pull (Function.Embedding.inl : AddrVars I Y ↪ ZeroVars I Y) U = U.toLeft := by
    ext x; simp
  unfold addressZero
  have he :
    eval (zeroCoeff clauses) U =
      eval (push Function.Embedding.inl (fun T => ClauseAddress.coeff clauses T + pureSelectors T)) U +
        ∑ i, eval (delta (zeroGuard i)) U := by
    simp only [eval, zeroCoeff, sum_add_distrib]
    rw [sum_comm]
  rw [he, eval_push, hs]
  have hsum : eval (fun T => ClauseAddress.coeff clauses T + pureSelectors T) U.toLeft =
      ClauseAddress.gadget clauses U.toLeft + eval pureSelectors U.toLeft := by
    unfold eval
    rw [sum_add_distrib]
    exact congrArg (· + eval pureSelectors U.toLeft) (ClauseAddress.eval_coeff clauses U.toLeft)
  rw [hsum, eval_pureSelectors, ClauseAddress.gadget]
  have hcancel (x y : Bit) : x + y + x = y := by
    rw [add_right_comm, ← two_mul]
    rw [show (2 : Bit) = 0 from rfl, zero_mul, zero_add]
  rw [hcancel]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [eval_delta]
  by_cases h : zeroGuard i ⊆ U <;> simp only [bit, h, if_true, if_false]

omit [Fintype Y] [DecidableEq I] [DecidableEq Y] in
omit [Fintype Y] [DecidableEq I] [DecidableEq Y] in
private theorem pick_inj : Function.Injective (pick (I := I) (Y := Y)) := by
  intro a b h
  apply ClauseAddress.choice_injective
  simpa only [pick, toLeft_disjSum] using congrArg Finset.toLeft h

omit [Fintype Y] in
private theorem pure_at_pick (a : I → Bool) (J : Finset Y) :
    pureSelectors ((ClauseAddress.choice a).disjSum J) = if J = ∅ then 1 else 0 := by
  classical
  unfold pureSelectors
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · have he : (ClauseAddress.choice a).disjSum J = pick a ↔ J = ∅ := by
      unfold pick
      rw [disjSum_eq_iff, toLeft_disjSum, toRight_disjSum, eq_comm (a := J)]
      simp
    unfold delta
    by_cases hj : J = ∅
    · rw [if_pos (he.mpr hj), if_pos hj]
    · rw [if_neg (fun h => hj (he.mp h)), if_neg hj]
  · intro b _ hb
    apply if_neg
    intro he
    exact hb (ClauseAddress.choice_injective (by simpa only [pick, toLeft_disjSum] using congrArg Finset.toLeft he)).symm

private theorem guard_inj : Function.Injective (zeroGuard (I := I) (Y := Y)) := by
  intro i j h
  by_contra hne
  have hi : (Sum.inl (Sum.inl (i,true)) : ZeroVars I Y) ∉ zeroGuard i := by
    simp [zeroGuard, selectorPair]
  have hj : (Sum.inl (Sum.inl (i,true)) : ZeroVars I Y) ∈ zeroGuard j := by
    simp [zeroGuard, selectorPair, hne]
  exact hi (h ▸ hj)

private theorem tag_guard (i : I) : Sum.inr () ∈ (zeroGuard i : Finset (ZeroVars I Y)) := by
  simp [zeroGuard, selectorPair]

private theorem guard_coeff (clauses : ClauseAddress.AddressedClauses I Y) (i : I) :
    zeroCoeff clauses (zeroGuard i) = 1 := by
  classical
  have hn : ¬ zeroGuard i ⊆ (univ : Finset (AddrVars I Y)).map
      (Function.Embedding.inl : AddrVars I Y ↪ ZeroVars I Y) := by
    intro h
    simpa using h (tag_guard i)
  unfold zeroCoeff push
  rw [if_neg hn, zero_add, sum_eq_single_of_mem i (mem_univ i)]
  · simp [delta]
  · intro j _ hj
    exact if_neg fun he => hj (guard_inj he).symm

def pickZero (a : I → Bool) : Finset (ZeroVars I Y) :=
  (pick a).map Function.Embedding.inl

omit [Fintype Y] [DecidableEq I] [DecidableEq Y] in
theorem pickZero_card (a : I → Bool) : (pickZero (Y := Y) a).card = Fintype.card I := by
  simp [pickZero, pick]

private theorem pickZero_not_guard (a : I → Bool) (i : I) :
    ¬ pickZero (Y := Y) a ⊆ zeroGuard i := by
  intro h
  have hm : (Sum.inl (Sum.inl (i,a i)) : ZeroVars I Y) ∈ pickZero (Y := Y) a := by
    simp [pickZero,pick]
  have hh := h hm
  simp [zeroGuard,selectorPair] at hh

private theorem zero_noCover_pick (clauses : ClauseAddress.AddressedClauses I Y) (a : I → Bool) :
    NoCover (zeroCoeff clauses) (pickZero a) ↔ ∀ y, ClauseAddress.h clauses a y = 1 := by
  classical
  have noGuard (S : Finset (ZeroVars I Y)) (hS : pickZero a ⊆ S) :
      (∑ i, delta (zeroGuard i) S) = 0 := by
    apply sum_eq_zero
    intro i _
    exact if_neg fun he => pickZero_not_guard a i (he ▸ hS)
  have hsame :
      (∀ J : Finset Y, ClauseAddress.paritySum (ClauseAddress.h clauses a) J =
           (if J = ∅ then 1 else 0)) ↔ ∀ y, ClauseAddress.h clauses a y = 1 := by
    have hd (J : Finset Y) : ClauseAddress.paritySum (fun t => if t = ∅ then 1 else 0) J = 1 := by
      change eval (delta ∅) J = 1
      rw [eval_delta]; simp [bit]
    constructor
    · intro hh y
      rw [← ClauseAddress.paritySum_involutive (ClauseAddress.h clauses a) y,
        show ClauseAddress.paritySum (ClauseAddress.h clauses a) =
          (fun t => if t = ∅ then 1 else 0) from funext hh, hd]
    · intro hh J
      have hf : ClauseAddress.h clauses a = ClauseAddress.paritySum (fun t => if t = ∅ then 1 else 0) :=
        funext fun y => (hh y).trans (hd y).symm
      rw [hf, ClauseAddress.paritySum_involutive]
  rw [← hsame]
  constructor
  · intro hz J
    let T := (ClauseAddress.choice a).disjSum J
    have hT : pickZero a ⊆ T.map Function.Embedding.inl := by
      apply map_subset_map.mpr
      exact disjSum_subset.mpr (by simp only [T, toLeft_disjSum, toRight_disjSum, Subset.rfl, empty_subset, and_self])
    have hin : T.map (Function.Embedding.inl : AddrVars I Y ↪ ZeroVars I Y) ⊆
        univ.map Function.Embedding.inl := map_subset_map.mpr (subset_univ _)
    have hr := hz _ hT
    rw [zeroCoeff, noGuard _ hT, add_zero, push, if_pos hin, pull_map, ClauseAddress.coeff_choice, pure_at_pick] at hr
    exact (by
      let x := ClauseAddress.paritySum (ClauseAddress.h clauses a) J
      let y : Bit := if J = ∅ then 1 else 0
      change x + y = 0 at hr
      change x = y
      have hm : y + y = 0 := by rw [← two_mul]; exact zero_mul y
      calc
        x = (x + y) + y := by rw [add_assoc, hm, add_zero]
        _ = y := by rw [hr, zero_add])
  · intro hh S hS
    rw [zeroCoeff, noGuard S hS, add_zero, push]
    split_ifs with hsub
    · let T := pull (Function.Embedding.inl : AddrVars I Y ↪ ZeroVars I Y) S
      have ha : ClauseAddress.choice a ⊆ T.toLeft := by
        rintro ⟨i,b⟩ hi
        rw [mem_toLeft, mem_pull]
        apply hS
        exact mem_map_of_mem _ (inl_mem_disjSum.mpr hi)
      by_cases he : T.toLeft = ClauseAddress.choice a
      · have hT : T = (ClauseAddress.choice a).disjSum T.toRight :=
          he ▸ (toLeft_disjSum_toRight (u := T)).symm
        change ClauseAddress.coeff clauses T + pureSelectors T = 0
        rw [hT, ClauseAddress.coeff_choice, pure_at_pick, hh, ← two_mul]
        exact zero_mul _
      · have hn (b : I → Bool) : T.toLeft ≠ ClauseAddress.choice b := by
          intro h
          apply he
          have hb : ClauseAddress.choice a = ClauseAddress.choice b :=
            eq_of_subset_of_card_le (by simpa only [h] using ha) (by simp)
          exact h.trans hb.symm
        have hc : ClauseAddress.coeff clauses T = 0 :=
          sum_eq_zero fun b _ => if_neg (hn b)
        have hp : pureSelectors T = 0 := by
          apply sum_eq_zero
          intro b _
          exact if_neg fun h => hn b (by simpa only [pick, toLeft_disjSum] using congrArg Finset.toLeft h)
        exact by rw [hc,hp,zero_add]
    · rfl

/-- Finite bounded-zero source endpoint. No promise on the addressed clauses is needed. -/
theorem addressZero_iff (clauses : ClauseAddress.AddressedClauses I Y)
    (hn : 0 < Fintype.card I) :
    BoundedDerivative (addressZero clauses) 0 (Fintype.card I) ↔
      ∃ a : I → Bool, ∀ y : Finset Y, ∃ i, (i,a i) ∈ clauses y := by
  unfold BoundedDerivative addressZero
  simp_rw [constant_zero_iff_noCover]
  constructor
  · rintro ⟨S,_,hs,hcard⟩
    have hm (i : I) : (Sum.inl (Sum.inl (i,true)) : ZeroVars I Y) ∈ S ∨
        (Sum.inl (Sum.inl (i,false)) : ZeroVars I Y) ∈ S := by
      by_contra! hh
      have hh' : S ⊆ zeroGuard (Y := Y) i := by
        intro x hx
        simp only [zeroGuard, selectorPair, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
        rintro (h | h)
        · exact hh.1 (h ▸ hx)
        · exact hh.2 (h ▸ hx)
      exact one_ne_zero ((guard_coeff clauses i).symm.trans (hs _ hh'))
    let a : I → Bool := fun i => decide ((Sum.inl (Sum.inl (i,true)) : ZeroVars I Y) ∈ S)
    have hsa : pickZero (Y := Y) a ⊆ S := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      have huv : u ∈ (ClauseAddress.choice a).map Function.Embedding.inl := by
        simpa [pick] using hu
      obtain ⟨⟨i,b⟩,hb,rfl⟩ := mem_map.mp huv
      have he := (ClauseAddress.mem_choice _ _ _).mp hb
      subst b
      by_cases ht : (Sum.inl (Sum.inl (i,true)) : ZeroVars I Y) ∈ S
      · simp [a,ht]
      · simpa [a,ht] using (hm i).resolve_left ht
    have heq : pickZero (Y := Y) a = S :=
      eq_of_subset_of_card_le hsa (by rw [pickZero_card]; exact hcard)
    rw [← heq, zero_noCover_pick] at hs
    exact ⟨a,fun y => (ClauseAddress.h_eq_one_iff clauses a y).mp (hs y)⟩
  · rintro ⟨a,ha⟩
    refine ⟨pickZero a, card_pos.mp (by rwa [pickZero_card]), ?_, (pickZero_card a).le⟩
    exact (zero_noCover_pick _ _).mpr (fun y => (ClauseAddress.h_eq_one_iff clauses a y).mpr (ha y))

end CNFCompiler
