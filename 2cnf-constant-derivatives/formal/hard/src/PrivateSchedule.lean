import PrivateLifetime

open CNFCompiler CNFTrace

namespace WidthPaper.FinalEmitter

set_option maxHeartbeats 1000000

private theorem prim_const {I : Type} (b : Bool) :
    PrivateSafe 1 (emit (.const b) : Builder I (Register I)) [] privateRefs :=
  safe_emit _ (keep := []) (by simp) (by simp [privateUses]) (by decide) (by simp [privateRefs])

private theorem prim_not {I : Type} (i : I) :
    PrivateSafe 1 (emit (.not (.inl i))) [] privateRefs :=
  safe_emit _ (keep := []) (by simp) (by simp [privateUses,privateRefs]) (by decide)
    (by simp [privateRefs])

private theorem prim_and {I : Type} (r s : Register I) :
    PrivateSafe 3 (emit (.and r s)) (privateRefs r ++ privateRefs s) privateRefs := by
  apply safe_emit _ (keep := privateRefs r ++ privateRefs s)
  · exact fun _ h => h
  · exact fun _ h => h
  · cases r <;> cases s <;> simp [privateRefs]
  · simp [privateRefs]

private theorem prim_xor {I : Type} (r s : Register I) :
    PrivateSafe 3 (emit (.xor r s)) (privateRefs r ++ privateRefs s) privateRefs := by
  apply safe_emit _ (keep := privateRefs r ++ privateRefs s)
  · exact fun _ h => h
  · exact fun _ h => h
  · cases r <;> cases s <;> simp [privateRefs]
  · simp [privateRefs]

/-- Lift a local proof into its enclosing scan. The bounded context
contains only registers kept across this local operation. -/
private theorem framed
    {I A : Type} {cap big : Nat} {p : Builder I A} {ins K current : List Nat}
    {outs wanted : A → List Nat}
    (h : PrivateSafe cap p ins outs) (hi : ins ++ K ⊆ current)
    (ho : ∀ a, wanted a ⊆ outs a ++ K) (hb : cap+K.length ≤ big) :
    PrivateSafe big p current wanted :=
  safe_mono (safe_output (safe_input (safe_context (K := K) h) hi) ho) hb

private theorem refs_length {I : Type} (r : Register I) : (privateRefs r).length ≤ 1 := by
  cases r <;> simp [privateRefs]

private theorem select_safe {I : Type} (i : I) (b : Bool) :
    PrivateSafe 1 (selectBit i b) [] privateRefs := by
  cases b
  · exact prim_not i
  · exact safe_pure (by simp [privateRefs])

private theorem andAddressBits_safe {I : Type} (pin : Fin k → I) (j : Fin (2^k))
    (ys : List (Fin k)) (r : Register I) :
    PrivateSafe 3 (addressAnd pin j ys r) (privateRefs r) privateRefs := by
  induction ys generalizing r with
  | nil => exact safe_pure (fun _ h => h)
  | cons y ys ih =>
    unfold addressAnd
    refine safe_bind (mid := fun s => privateRefs r ++ privateRefs s) ?_ (fun s => ?_)
    · apply framed (K := privateRefs r) (select_safe (pin y) (j.val.testBit y.val))
      · simp
      · intro x z
        simp only [List.mem_append]
        exact Or.symm
      · have := refs_length r
        omega
    · exact safe_bind (prim_and r s) ih

private theorem addressEq_safe {I : Type} (pin : Fin k → I) (j : Fin (2^k)) :
    PrivateSafe 3 (addressEq pin j) [] privateRefs := by
  unfold addressEq
  exact safe_bind (safe_mono (prim_const true) (by decide)) (andAddressBits_safe pin j _)

private theorem xorRows_safe {I : Type} (pin : Fin k → I) (js : List (Fin (2^k))) (r : Register I) :
    PrivateSafe 4 (xorRows pin js r) (privateRefs r) privateRefs := by
  induction js generalizing r with
  | nil => exact safe_pure (fun _ h => h)
  | cons j js ih =>
    unfold xorRows
    refine safe_bind (mid := fun s => privateRefs r ++ privateRefs s) ?_ (fun s => ?_)
    · apply framed (K := privateRefs r) (addressEq_safe pin j)
      · simp
      · intro x z
        simp only [List.mem_append]
        exact Or.symm
      · have := refs_length r
        omega
    · exact safe_bind (safe_mono (prim_xor r s) (by decide)) ih

private theorem excludes_safe {I : Type} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) (v : Bool) :
    PrivateSafe 4 (excludes p rows i v) [] privateRefs := by
  unfold excludes
  exact safe_bind (safe_mono (prim_const true) (by decide)) (xorRows_safe p.address _)

private theorem failure_safe {I : Type} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) :
    PrivateSafe 5 (failureFactor p rows i) [] privateRefs := by
  unfold failureFactor
  refine safe_bind (safe_mono (excludes_safe p rows i true) (by decide)) (fun a => ?_)
  have ha : PrivateSafe 5 (emit (.and (.inl (p.selector i true)) a)) (privateRefs a) privateRefs := by
    simpa [privateRefs] using safe_mono (prim_and (.inl (p.selector i true)) a) (by decide : 3 ≤ 5)
  refine safe_bind ha (fun partA => ?_)
  refine safe_bind (mid := fun b => privateRefs b ++ privateRefs partA) ?_ (fun b => ?_)
  · apply framed (K := privateRefs partA) (excludes_safe p rows i false)
    · simp
    · exact fun _ _ h => h
    · have := refs_length partA
      omega
  · refine safe_bind (mid := fun partB => privateRefs partA ++ privateRefs partB) ?_ (fun partB => ?_)
    · apply framed (K := privateRefs partA) (prim_and (.inl (p.selector i false)) b)
      · simp [privateRefs]
      · intro x z
        simp only [List.mem_append]
        exact Or.symm
      · have := refs_length partA
        omega
    · exact safe_mono (prim_xor partA partB) (by decide)

private def kept {I : Type} (xs : List (Register I)) : List Nat :=
  xs.flatMap privateRefs

private theorem kept_length {I : Type} (xs : List (Register I)) : (kept xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have := refs_length x
    simp only [kept,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

macro "reg_mem" : tactic =>
  `(tactic| (simp only [kept,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append,
    List.mem_append,List.mem_cons,privateRefs] at *; aesop))

private theorem scanOne_safe {I : Type} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (xs : List (Fin n))
    (l r : Register I) :
    PrivateSafe 8 (scanOne p rows xs l r) (kept [l,r]) (fun pair => kept [pair.1,pair.2]) := by
  induction xs generalizing l r with
  | nil => exact safe_pure (fun _ h => h)
  | cons i xs ih =>
    unfold scanOne
    refine safe_bind (mid := fun f => kept [l,f,r]) ?_ (fun f => ?_)
    · apply framed (K := kept [l,r]) (prim_xor (.inl (p.selector i true)) (.inl (p.selector i false)))
      · intro _ h; reg_mem
      · intro _ _ h; reg_mem
      · have hlen := kept_length [l,r]
        simp only [List.length_cons,List.length_nil] at hlen
        omega
    refine safe_bind (mid := fun l' => kept [l',r]) ?_ (fun l' => ?_)
    · apply framed (K := kept [r]) (prim_and l f)
      · intro _ h; reg_mem
      · intro _ _ h; reg_mem
      · have hlen := kept_length [r]
        simp only [List.length_cons,List.length_nil] at hlen
        omega
    refine safe_bind (mid := fun f => kept [l',r,f]) ?_ (fun f => ?_)
    · apply framed (K := kept [l',r]) (failure_safe p rows i)
      · intro _ h; reg_mem
      · intro _ _ h; reg_mem
      · have hlen := kept_length [l',r]
        simp only [List.length_cons,List.length_nil] at hlen
        omega
    refine safe_bind (mid := fun r' => kept [l',r']) ?_ (fun r' => ih l' r')
    apply framed (K := kept [l']) (prim_and r f)
    · intro _ h; reg_mem
    · intro _ _ h; reg_mem
    · have hlen := kept_length [l']
      simp only [List.length_cons,List.length_nil] at hlen
      omega

private theorem scanZero_safe {I : Type} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (xs : List (Fin n))
    (P T R : Register I) :
    PrivateSafe 8 (scanZero p rows xs P T R) (kept [P,T,R])
      (fun a => kept [a.1,a.2.1,a.2.2]) := by
  induction xs generalizing P T R with
  | nil => exact safe_pure (fun _ h => h)
  | cons i xs ih =>
    unfold scanZero
    refine safe_bind (mid := fun xy => kept [P,T,R,xy]) ?_ (fun xy => ?_)
    · apply framed (K := kept [P,T,R]) (prim_and (.inl (p.selector i true)) (.inl (p.selector i false)))
      · intro _ h; reg_mem
      · intro _ _ h; reg_mem
      · have hlen := kept_length [P,T,R]
        simp only [List.length_cons,List.length_nil] at hlen
        omega
    refine safe_bind (mid := fun x => kept [P,R,xy,x]) ?_ (fun x => ?_)
    · apply framed (K := kept [P,R,xy]) (prim_and xy T)
      · intro _ h; reg_mem
      · intro _ _ h; reg_mem
      · have hlen := kept_length [P,R,xy]
        simp only [List.length_cons,List.length_nil] at hlen
        omega
    refine safe_bind (mid := fun T' => kept [P,R,xy,T']) ?_ (fun T' => ?_)
    · apply framed (K := kept [P,R,xy]) (prim_xor x P)
      · intro _ h; reg_mem
      · intro _ _ h; reg_mem
      · have hlen := kept_length [P,R,xy]
        simp only [List.length_cons,List.length_nil] at hlen
        omega
    refine safe_bind (mid := fun P' => kept [P',T',R]) ?_ (fun P' => ?_)
    · apply framed (K := kept [T',R]) (prim_and xy P)
      · intro _ h; reg_mem
      · intro _ _ h; reg_mem
      · have hlen := kept_length [T',R]
        simp only [List.length_cons,List.length_nil] at hlen
        omega
    refine safe_bind (mid := fun f => kept [P',T',R,f]) ?_ (fun f => ?_)
    · apply framed (K := kept [P',T',R]) (failure_safe p rows i)
      · intro _ h; reg_mem
      · intro _ _ h; reg_mem
      · have hlen := kept_length [P',T',R]
        simp only [List.length_cons,List.length_nil] at hlen
        omega
    refine safe_bind (mid := fun R' => kept [P',T',R']) ?_ (fun R' => ih P' T' R')
    apply framed (K := kept [P',T']) (prim_and R f)
    · intro _ h; reg_mem
    · intro _ _ h; reg_mem
    · have hlen := kept_length [P',T']
      simp only [List.length_cons,List.length_nil] at hlen
      omega

private theorem andAddress_safe {I : Type} (pin : Fin k → I) (ys : List (Fin k)) (r : Register I) :
    PrivateSafe 3 (andAddress pin ys r) (privateRefs r) privateRefs := by
  induction ys generalizing r with
  | nil => exact safe_pure (fun _ h => h)
  | cons y ys ih =>
    unfold andAddress
    refine safe_bind ?_ ih
    simpa [privateRefs] using prim_and r (.inl (pin y))

theorem programOne_private_safe {I : Type} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) :
    PrivateSafe 8 (programOne p rows) [] privateRefs := by
  unfold programOne
  refine safe_bind (safe_mono (prim_const true) (by decide)) (fun l => ?_)
  refine safe_bind (mid := fun r => kept [l,r]) ?_ (fun r => ?_)
  · apply framed (K := kept [l]) (prim_const true)
    · intro _ h; reg_mem
    · intro _ _ h; reg_mem
    · have hlen := kept_length [l]
      simp only [List.length_cons,List.length_nil] at hlen
      omega
  refine safe_bind (scanOne_safe p rows _ l r) (fun pair => ?_)
  obtain ⟨a,b⟩ := pair
  simpa only [kept,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
    safe_mono (prim_xor a b) (by decide : 3 ≤ 8)

theorem programZero_private_safe {I : Type} (p : Pins I n k) (tag : I)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) :
    PrivateSafe 8 (programZero p tag rows) [] privateRefs := by
  unfold programZero
  refine safe_bind (mid := fun _ => []) (safe_output (safe_mono (prim_const true) (by decide)) (by simp))
    (fun _ => ?_)
  refine safe_bind (safe_mono (prim_const true) (by decide)) (fun r => ?_)
  refine safe_bind (mid := fun P => kept [P,r]) ?_ (fun P => ?_)
  · apply framed (K := kept [r]) (prim_const true)
    · intro _ h; reg_mem
    · intro _ _ h; reg_mem
    · have hlen := kept_length [r]
      simp only [List.length_cons,List.length_nil] at hlen
      omega
  refine safe_bind (mid := fun T => kept [P,T,r]) ?_ (fun T => ?_)
  · apply framed (K := kept [P,r]) (prim_const false)
    · intro _ h; reg_mem
    · intro _ _ h; reg_mem
    · have hlen := kept_length [P,r]
      simp only [List.length_cons,List.length_nil] at hlen
      omega
  refine safe_bind (scanZero_safe p rows _ P T r) (fun a => ?_)
  obtain ⟨P',T',R'⟩ := a
  refine safe_bind (mid := fun t => kept [t,R']) ?_ (fun t => ?_)
  · apply framed (K := kept [R']) (prim_and T' (.inl tag))
    · intro _ h; reg_mem
    · intro _ _ h; reg_mem
    · have hlen := kept_length [R']
      simp only [List.length_cons,List.length_nil] at hlen
      omega
  refine safe_bind (mid := fun g => kept [g,R']) ?_ (fun g => ?_)
  · apply framed (K := kept [R']) (andAddress_safe p.address _ t)
    · intro _ h; reg_mem
    · intro _ _ h; reg_mem
    · have hlen := kept_length [R']
      simp only [List.length_cons,List.length_nil] at hlen
      omega
  simpa only [kept,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
    safe_mono (prim_xor g R') (by decide : 3 ≤ 8)

end WidthPaper.FinalEmitter
