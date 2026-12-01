import AddressScan
import ReductionBoundary

namespace CNFTrace

open Finset Crown CrownCompose CNFCompiler
open scoped BigOperators

theorem productOf_set [DecidableEq α] (f : α → Bit) (xs : List α) (h : xs.Nodup) :
    productOf f xs = ∏ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp [productOf]
  | cons x xs ih =>
    have hh := List.nodup_cons.mp h
    simp only [productOf,List.map_cons,List.prod_cons,List.toFinset_cons]
    rw [prod_insert (by simpa using hh.1), ← ih hh.2]
    rfl

theorem productOf_finRange (f : Fin n → Bit) :
    productOf f (List.finRange n) = ∏ i, f i := by
  rw [productOf_set _ _ (List.nodup_finRange _)]
  congr 1
  ext i
  simp

theorem omission_set [DecidableEq α] (f : α → Bit) (xs : List α) (h : xs.Nodup) :
    omission f xs = ∑ x ∈ xs.toFinset, ∏ y ∈ xs.toFinset.erase x, f y := by
  classical
  induction xs with
  | nil => simp [omission]
  | cons x xs ih =>
    have hn := List.nodup_cons.mp h
    have hx : x ∉ xs.toFinset := by simpa using hn.1
    rw [List.toFinset_cons, sum_insert hx, erase_insert hx, omission, productOf_set _ _ hn.2,
      ih hn.2, mul_sum]
    congr 1
    apply sum_congr rfl
    intro y hy
    have hxy : x ≠ y := fun he => hx (he ▸ hy)
    rw [erase_insert_of_ne hxy, prod_insert (fun h' => hx (mem_erase.mp h').2)]

theorem omission_finRange (f : Fin n → Bit) :
    omission f (List.finRange n) = ∑ i, ∏ j ∈ (univ : Finset (Fin n)).erase i, f j := by
  rw [omission_set _ _ (List.nodup_finRange _)]
  have hx : (List.finRange n).toFinset = univ := by ext; simp
  rw [hx]

private theorem read_one_addr (n k : Nat) (U : Finset (AddrVars (Fin n) (Fin k))) :
    trueSet (readBits U ∘ (onePins n k).address) = U.toRight := by
  ext j
  simp [readBits,onePins,Function.comp_def]

private theorem read_zero_addr (n k : Nat) (U : Finset (ZeroVars (Fin n) (Fin k))) :
    trueSet (readBits U ∘ (zeroPins n k).address) = U.toLeft.toRight := by
  ext j
  simp [readBits,zeroPins,Function.comp_def]

private theorem sel_one (n k : Nat) (U : Finset (AddrVars (Fin n) (Fin k))) (i : Fin n) (v : Bool) :
    sel (readBits U) (onePins n k) i v = if (i,v) ∈ U.toLeft then 1 else 0 := by
  simp [sel,onePins,readBits,b]

private theorem sel_zero (n k : Nat) (U : Finset (ZeroVars (Fin n) (Fin k))) (i : Fin n) (v : Bool) :
    sel (readBits U) (zeroPins n k) i v = if (i,v) ∈ U.toLeft.toLeft then 1 else 0 := by
  simp [sel,zeroPins,readBits,b]

theorem valueOne_source (s : WidthPaper.SAT3) (h : 0 < (normalized s).length)
    (U : Finset (AddrVars (Fin s.n) (Fin (addressWidth s)))) :
    valueOne (readBits U) (onePins s.n (addressWidth s)) (rowClause s h) =
      ClauseAddress.gadget (addressed s h) U := by
  simp only [valueOne,productOf_finRange,oneFactor,factorValue,sel_one,excluded,matching,
    read_one_addr,ClauseAddress.gadget,ClauseAddress.g,addressed,Function.comp_apply]

private theorem zeroGuard_subset (n k : Nat) (U : Finset (ZeroVars (Fin n) (Fin k))) (i : Fin n) :
    zeroGuard i ⊆ U ↔
      Sum.inr () ∈ U ∧ (∀ y, y ∈ U.toLeft.toRight) ∧
        ∀ j : Fin n, j ≠ i → (j,true) ∈ U.toLeft.toLeft ∧ (j,false) ∈ U.toLeft.toLeft := by
  simp only [zeroGuard,selectorPair,subset_iff,mem_sdiff,mem_univ,true_and,
    mem_insert,mem_singleton]
  constructor
  · intro h
    have ht : Sum.inr () ∈ U := h (by simp)
    refine ⟨ht,fun y => ?_,fun j hj => ⟨?_,?_⟩⟩
    · have he : Sum.inl (Sum.inr y) ∈ U := h (by simp)
      simpa using he
    · have he : Sum.inl (Sum.inl (j,true)) ∈ U := h (by simp [hj])
      simpa using he
    · have he : Sum.inl (Sum.inl (j,false)) ∈ U := h (by simp [hj])
      simpa using he
  · rintro ⟨he,hy,hs⟩ x hx
    rcases x with ((⟨j,v⟩ | y) | ⟨⟩)
    · have hj : j ≠ i := by
        intro hji
        subst j
        cases v <;> simp_all
      cases v
      · simpa using (hs j hj).2
      · simpa using (hs j hj).1
    · simpa using hy y
    · exact he

private theorem product_indicator (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (∏ j ∈ S, if p j then (1 : Bit) else 0) =
      if ∀ j ∈ S, p j then 1 else 0 := by
  classical
  by_cases h : ∀ j ∈ S, p j
  · rw [if_pos h]
    exact prod_eq_one fun j hj => if_pos (h j hj)
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j,hj,hp⟩ := h
    exact prod_eq_zero hj (if_neg hp)

private theorem guard_product (n k : Nat) (U : Finset (ZeroVars (Fin n) (Fin k))) (i : Fin n) :
    (∏ j ∈ (univ : Finset (Fin n)).erase i, pairFactor (readBits U) (zeroPins n k) j) *
       b (readBits U (.inr ())) *
       (∏ y, b (readBits U ((zeroPins n k).address y))) =
      @bit (zeroGuard i ⊆ U) (Classical.propDecidable _) := by
  classical
  have hm (j : Fin n) :
      pairFactor (readBits U) (zeroPins n k) j =
        if (j,true) ∈ U.toLeft.toLeft ∧ (j,false) ∈ U.toLeft.toLeft then 1 else 0 := by
    unfold pairFactor
    rw [sel_zero,sel_zero]
    split <;> split <;> simp_all
  have htag : b (readBits U (.inr ())) = if Sum.inr () ∈ U then 1 else 0 := by
    simp [readBits,b]
  have hy : (∏ y : Fin k, b (readBits U ((zeroPins n k).address y))) =
      if ∀ y, y ∈ U.toLeft.toRight then 1 else 0 := by
    simp only [zeroPins,readBits,b,decide_eq_true_eq]
    rw [product_indicator]
    simp
  simp_rw [hm]
  rw [product_indicator,htag,hy]
  have hs :
      (∀ j ∈ (univ : Finset (Fin n)).erase i,
        (j,true) ∈ U.toLeft.toLeft ∧ (j,false) ∈ U.toLeft.toLeft) ↔
      ∀ j : Fin n, j ≠ i → (j,true) ∈ U.toLeft.toLeft ∧ (j,false) ∈ U.toLeft.toLeft := by
    simp
  unfold bit
  simp only [zeroGuard_subset,hs]
  split <;> split <;> split <;> simp_all

theorem valueZero_source (s : WidthPaper.SAT3) (h : 0 < (normalized s).length)
    (U : Finset (ZeroVars (Fin s.n) (Fin (addressWidth s)))) :
    valueZero (readBits U) (zeroPins s.n (addressWidth s)) (.inr ()) (rowClause s h) =
      addressZero (addressed s h) U := by
  rw [addressZero_formula]
  unfold valueZero
  rw [omission_finRange,productOf_finRange,productOf_finRange,sum_mul,sum_mul,add_comm]
  congr 1
  · simp [factorValue,sel_zero,excluded,matching,read_zero_addr,ClauseAddress.g,addressed]
  · exact sum_congr rfl (fun i _ => guard_product _ _ U i)

structure Checked (I : Type) [DecidableEq I] where
  table : Table I
  valid : CodeValid table
  result : Register I
  resultBound : ∀ k, result = .inr k → k < table.length

def Checked.gates [DecidableEq I] (c : Checked I) : Netlist I c.table.length :=
  lower c.table c.valid

def outputRef (m : Nat) : (r : Register I) → (∀ k, r = .inr k → k < m) → I ⊕ Fin m
  | .inl i, _ => .inl i
  | .inr k, h => .inr ⟨k,h k rfl⟩

def Checked.out [DecidableEq I] (c : Checked I) : I ⊕ Fin c.table.length :=
  outputRef c.table.length c.result c.resultBound

private theorem outputRef_eval (a : I → Bool) (z : List Bool) (m : Nat)
    (r : Register I) (h : ∀ k, r = .inr k → k < m) :
    (Sum.elim a (fun i : Fin m => z[i.val]?.getD false)) (outputRef m r h) = read a z r := by
  cases r <;> rfl

theorem model_nil [DecidableEq I] (a : I → Bool) : Model a [] [] := by
  refine ⟨rfl,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩

theorem run_valid [DecidableEq I] (p : Builder I (Register I)) (f : (I → Bool) → Bit)
    (hs : ∀ a, Simulation a [] p (f a) (BitAt a)) :
    CodeValid (p.run []).2 ∧ ∀ k, (p.run []).1 = .inr k → k < (p.run []).2.length := by
  let a : I → Bool := fun _ => false
  obtain ⟨z,_,hv,hr⟩ := hs a [] [] (Extends.refl _) (model_nil a)
  exact ⟨hv.2.1,fun k hk => hv.1 ▸ hr.1 k hk⟩

def certify [DecidableEq I] (p : Builder I (Register I)) (f : (I → Bool) → Bit)
    (hs : ∀ a, Simulation a [] p (f a) (BitAt a)) : Checked I :=
  ⟨(p.run []).2,(run_valid p f hs).1,(p.run []).1,(run_valid p f hs).2⟩

theorem certify_trace [DecidableEq I] (p : Builder I (Register I)) (f : (I → Bool) → Bit)
    (hs : ∀ a, Simulation a [] p (f a) (BitAt a)) (a : I → Bool) :
    let c := certify p f hs
    b (Sum.elim a (trace c.gates a) c.out) = f a := by
  obtain ⟨z,_,hm,hr⟩ := hs a [] [] (Extends.refl _) (model_nil a)
  dsimp only [Checked.gates,certify]
  rw [← lower_model hm]
  exact (congrArg b (outputRef_eval a z _ _ _)).trans hr.read_b

noncomputable def checkedOne (s : WidthPaper.SAT3) (h : 0 < (normalized s).length) :
    Checked (AddrVars (Fin s.n) (Fin (addressWidth s))) :=
  certify (programOne (onePins s.n (addressWidth s)) (rowClause s h)) _
    (fun a => programOne_sim a [] _ _)

noncomputable def checkedZero (s : WidthPaper.SAT3) (h : 0 < (normalized s).length) :
    Checked (ZeroVars (Fin s.n) (Fin (addressWidth s))) :=
  certify (programZero (zeroPins s.n (addressWidth s)) (.inr ()) (rowClause s h)) _
    (fun a => programZero_sim a [] _ _ _)

theorem checkedOne_trace (s : WidthPaper.SAT3) (h : 0 < (normalized s).length)
    (U : Finset (AddrVars (Fin s.n) (Fin (addressWidth s)))) :
    let c := checkedOne s h
    b (Sum.elim (readBits U) (trace c.gates (readBits U)) c.out) =
      ClauseAddress.gadget (addressed s h) U :=
  (certify_trace _ _ _ (readBits U)).trans (valueOne_source s h U)

theorem checkedZero_trace (s : WidthPaper.SAT3) (h : 0 < (normalized s).length)
    (U : Finset (ZeroVars (Fin s.n) (Fin (addressWidth s)))) :
    let c := checkedZero s h
    b (Sum.elim (readBits U) (trace c.gates (readBits U)) c.out) =
      addressZero (addressed s h) U :=
  (certify_trace _ _ _ (readBits U)).trans (valueZero_source s h U)

end CNFTrace
