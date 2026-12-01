import GateCNF

namespace CNFTrace

open CNFCompiler

abbrev Register (I : Type) := I ⊕ Nat
abbrev Table (I : Type) := List (Gate (Register I))
abbrev Builder (I : Type) := StateM (Table I)

def emit (g : Gate (Register I)) : Builder I (Register I) :=
  fun t => (.inr t.length, t ++ [g])

@[simp] theorem run_emit (g : Gate (Register I)) (t : Table I) :
    (emit g).run t = (.inr t.length,t ++ [g]) := rfl

def CodeValid [DecidableEq I] (t : Table I) : Prop :=
  ∀ (j : Fin t.length) (k : Nat), (Sum.inr k : Register I) ∈ (t.get j).scope → k < j.val

def read (a : I → Bool) (z : List Bool) : Register I → Bool :=
  Sum.elim a (fun k => z[k]?.getD false)

def Represents (a : I → Bool) (z : List Bool) (r : Register I) (v : Bool) : Prop :=
  (∀ k, r = .inr k → k < z.length) ∧ read a z r = v

def Model [DecidableEq I] (a : I → Bool) (t : Table I) (z : List Bool) : Prop :=
  t.length = z.length ∧ CodeValid t ∧
  ∀ j : Fin t.length, z[j.val]?.getD false = (t.get j).eval (read a (z.take j.val))

def Extends (z z' : List Bool) : Prop := ∃ tail, z' = z ++ tail

theorem Extends.refl (z : List Bool) : Extends z z := ⟨[],by simp⟩

theorem Extends.trans {x y z : List Bool} (h : Extends x y) (h' : Extends y z) :
    Extends x z := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨u,rfl⟩ := h'
  exact ⟨t ++ u,by simp [List.append_assoc]⟩

theorem Represents.mono {a : I → Bool} {z z' : List Bool} {r : Register I} {v : Bool}
    (h : Represents a z r v) (he : Extends z z') : Represents a z' r v := by
  obtain ⟨t,rfl⟩ := he
  cases r with
  | inl i => exact ⟨by simp, h.2⟩
  | inr k =>
    have hk := h.1 k rfl
    exact ⟨by intro p hp; cases hp; simp; omega, by simpa [read,List.getElem?_append_left hk] using h.2⟩

theorem represents_input (a : I → Bool) (z : List Bool) (i : I) :
    Represents a z (.inl i) (a i) := ⟨by simp,rfl⟩

def Simulation [DecidableEq I] (a : I → Bool) (z₀ : List Bool) (p : Builder I A)
    (v : B) (R : List Bool → A → B → Prop) : Prop :=
  ∀ t z, Extends z₀ z → Model a t z →
    ∃ z', Extends z z' ∧ Model a (p.run t).2 z' ∧ R z' (p.run t).1 v

theorem sim_pure [DecidableEq I] {a : I → Bool} {z : List Bool} {r : A} {v : B}
    {R : List Bool → A → B → Prop} (h : ∀ z', Extends z z' → R z' r v) :
    Simulation a z (pure r) v R := by
  intro t z' hzc hm
  exact ⟨z',Extends.refl _,hm,h _ hzc⟩

theorem sim_bind [DecidableEq I] {a : I → Bool} {z : List Bool}
    {p : Builder I A} {g : A → Builder I B} {x : U} {y : V}
    {R : List Bool → A → U → Prop} {Q : List Bool → B → V → Prop}
    (hp : Simulation a z p x R)
    (hg : ∀ z' r, Extends z z' → R z' r x → Simulation a z' (g r) y Q) :
    Simulation a z (p >>= g) y Q := by
  intro t tval hz hmod
  obtain ⟨u,hu,hm,hr⟩ := hp _ _ hz hmod
  obtain ⟨w,hw,hm',hr'⟩ := hg u (p.run t).1 (hz.trans hu) hr _ _ (Extends.refl _) hm
  exact ⟨w,hu.trans hw,hm',hr'⟩

theorem sim_gate [DecidableEq I] {a : I → Bool} {z₀ : List Bool} (g : Gate (Register I))
    (values : Register I → Bool) (h : ∀ r ∈ g.scope, Represents a z₀ r (values r)) :
    Simulation a z₀ (emit g) (g.eval values) (Represents a) := by
  intro t z hz hm
  obtain ⟨hlen,hvalid,heval⟩ := hm
  let v := g.eval values
  have hv : g.eval (read a z) = v :=
    Gate.eval_congr g (fun r hr => ((h r hr).mono hz).2)
  have hscope (k : Nat) (hk : Sum.inr k ∈ g.scope) : k < t.length := by
    rw [hlen]
    exact ((h (.inr k) hk).mono hz).1 _ rfl
  refine ⟨z ++ [v],⟨[v],rfl⟩,⟨by simp [hlen],?_,?_⟩,?_⟩
  · intro j k hj
    by_cases hj' : j.val < t.length
    · apply hvalid ⟨j.val,hj'⟩ k
      simpa [List.get_eq_getElem,List.getElem_append_left hj'] using hj
    · have hlast : j.val = t.length := by
        have hh := j.isLt
        simp at hh
        omega
      have hg : ((emit g).run t).2.get j = g := by
        simp [List.get_eq_getElem,List.getElem_append_right,hlast]
      rw [hg] at hj
      rw [hlast]
      exact hscope k hj
  · intro j
    by_cases hj' : j.val < t.length
    · have hjz : j.val < z.length := by omega
      simpa [List.get_eq_getElem,List.getElem_append_left hj',
        List.getElem?_append_left hjz,List.take_append_of_le_length (Nat.le_of_lt hjz)] using
        heval ⟨j.val,hj'⟩
    · have hlast : j.val = t.length := by
        have hh := j.isLt
        simp at hh
        omega
      have hzlast : j.val = z.length := hlast.trans hlen
      have hg : ((emit g).run t).2.get j = g := by
        simp [List.get_eq_getElem,List.getElem_append_right,hlast]
      rw [hg]
      simp [hzlast,hv]
  · have hsz : t.length < (z ++ [v]).length := by simp [hlen]
    refine ⟨by intro k hk; cases hk; exact hsz,?_⟩
    simp [read,hlen,v]

end CNFTrace
