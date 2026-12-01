import GateCount

open CNFCompiler CNFTrace

namespace WidthPaper.FinalEmitter

def privateRefs {I : Type} : Register I → List Nat
  | .inl _ => []
  | .inr k => [k]

def privateUses {I : Type} : Gate (Register I) → List Nat
  | .const _ => []
  | .not r => privateRefs r
  | .and r s | .xor r s => privateRefs r ++ privateRefs s

/-- At a gate one may discard earlier registers, but the operands still
required by this gate must survive. The output is the unique fresh index.
The next gate starts with the selected list plus that newly created index. -/
inductive PrivateRun {I : Type} (cap : Nat) :
    Nat → List Nat → List (Gate (Register I)) → List Nat → Prop
  | stop {i a b} (h : b ⊆ a) : PrivateRun cap i a [] b
  | step {i a gate tail b} (keep : List Nat)
      (old : keep ⊆ a) (use : privateUses gate ⊆ keep)
      (small : keep.length+1 ≤ cap)
      (later : PrivateRun cap (i+1) (i :: keep) tail b) :
      PrivateRun cap i a (gate :: tail) b

theorem PrivateRun.restrict_output {I : Type} {cap i : Nat} {a b c : List Nat} {t : Table I}
    (h : PrivateRun cap i a t b) (hb : c ⊆ b) : PrivateRun cap i a t c := by
  induction h with
  | stop h => exact .stop (hb.trans h)
  | step keep old use small later ih => exact .step keep old use small (ih hb)

theorem PrivateRun.widen_input {I : Type} {cap i : Nat} {a b c : List Nat} {t : Table I}
    (h : PrivateRun cap i a t b) (ha : a ⊆ c) : PrivateRun cap i c t b := by
  cases h with
  | stop h => exact .stop (h.trans ha)
  | step keep old use small later => exact .step keep (old.trans ha) use small later

theorem PrivateRun.append {I : Type} {cap i : Nat} {a b c : List Nat} {t u : Table I}
    (h : PrivateRun cap i a t b) (h' : PrivateRun cap (i+t.length) b u c) :
    PrivateRun cap i a (t++u) c := by
  induction h with
  | @stop j a b h =>
    rw [List.nil_append]
    simp only [List.length_nil,Nat.add_zero] at h'
    exact h'.widen_input h
  | @step i a g tail b keep old use small later ih =>
    exact .step keep old use small (ih (by simpa only [List.length_cons,Nat.add_succ,
      Nat.succ_add] using h'))

private theorem append_context {a b k : List Nat}
    (h : a ⊆ b) : a ++ k ⊆ b ++ k := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ (h hx)
  · exact List.mem_append_right _ hx

theorem PrivateRun.mono {I : Type} {cap big i : Nat} {a b : List Nat} {t : Table I}
    (h : PrivateRun cap i a t b) (hb : cap ≤ big) : PrivateRun big i a t b := by
  induction h with
  | stop h => exact .stop h
  | step keep old use small later ih => exact .step keep old use (small.trans hb) ih

theorem PrivateRun.keep_context {I : Type} {cap i : Nat} {a b : List Nat} {t : Table I}
    (h : PrivateRun cap i a t b) (K : List Nat) :
    PrivateRun (cap+K.length) i (a++K) t (b++K) := by
  induction h with
  | stop h => exact .stop (append_context h)
  | step keep old use small later ih =>
    refine .step (keep++K) (append_context old)
      (fun v hv => List.mem_append_left _ (use hv)) ?_ ih
    simp only [List.length_append]
    omega

def PrivateSafe {I A : Type} (cap : Nat) (p : Builder I A) (ins : List Nat)
    (outs : A → List Nat) : Prop :=
  ∀ t, ∃ suffix, (p.run t).2 = t ++ suffix ∧
    PrivateRun cap t.length ins suffix (outs (p.run t).1)

theorem safe_pure {I A : Type} {cap : Nat} {a : A} {ins : List Nat} {outs : A → List Nat}
    (h : outs a ⊆ ins) : PrivateSafe cap (pure a : Builder I A) ins outs := by
  exact fun t => ⟨[],by change t = t ++ []; simp,.stop h⟩

theorem safe_emit {I : Type} {cap : Nat} (g : Gate (Register I)) {ins keep : List Nat}
    {outs : Register I → List Nat}
    (old : keep ⊆ ins) (used : privateUses g ⊆ keep) (small : keep.length+1 ≤ cap)
    (out : ∀ j, outs (.inr j) ⊆ j :: keep) : PrivateSafe cap (emit g) ins outs :=
  fun _ => ⟨[g], rfl, .step keep old used small (.stop (out _))⟩

theorem safe_bind {I A B : Type} {cap : Nat} {p : Builder I A} {q : A → Builder I B}
    {ins : List Nat} {mid : A → List Nat} {outs : B → List Nat}
    (hp : PrivateSafe cap p ins mid) (hq : ∀ x, PrivateSafe cap (q x) (mid x) outs) :
    PrivateSafe cap (p >>= q) ins outs := by
  intro t
  obtain ⟨a,ha,hpa⟩ := hp t
  obtain ⟨b,hb,hqb⟩ := hq (p.run t).1 (p.run t).2
  refine ⟨a++b,?_,?_⟩
  · change ((q (p.run t).1).run (p.run t).2).2 = _
    rw [hb,ha,List.append_assoc]
  · change PrivateRun cap t.length ins (a++b) (outs ((q (p.run t).1).run (p.run t).2).1)
    have hlen : (p.run t).2.length = t.length+a.length := by simp [ha]
    exact hpa.append (hlen ▸ hqb)

theorem safe_input {I A : Type} {cap : Nat} {p : Builder I A} {ins wide : List Nat}
    {outs : A → List Nat} (h : PrivateSafe cap p ins outs) (hw : ins ⊆ wide) :
    PrivateSafe cap p wide outs := by
  intro t
  obtain ⟨a,ha,hr⟩ := h t
  exact ⟨a,ha,hr.widen_input hw⟩

theorem safe_output {I A : Type} {cap : Nat} {p : Builder I A} {ins : List Nat}
    {outs tight : A → List Nat} (h : PrivateSafe cap p ins outs) (hw : ∀ a, tight a ⊆ outs a) :
    PrivateSafe cap p ins tight := by
  intro t
  obtain ⟨a,ha,hr⟩ := h t
  exact ⟨a,ha,hr.restrict_output (hw _)⟩

theorem safe_mono {I A : Type} {cap big : Nat} {p : Builder I A} {ins : List Nat}
    {outs : A → List Nat} (h : PrivateSafe cap p ins outs) (hb : cap ≤ big) :
    PrivateSafe big p ins outs := by
  intro t
  obtain ⟨a,ha,hr⟩ := h t
  exact ⟨a,ha,hr.mono hb⟩

theorem safe_context {I A : Type} {cap : Nat} {p : Builder I A} {ins K : List Nat}
    {outs : A → List Nat} (h : PrivateSafe cap p ins outs) :
    PrivateSafe (cap+K.length) p (ins++K) (fun x => outs x ++ K) := by
  intro t
  obtain ⟨a,ha,hr⟩ := h t
  exact ⟨a,ha,hr.keep_context K⟩

end WidthPaper.FinalEmitter
