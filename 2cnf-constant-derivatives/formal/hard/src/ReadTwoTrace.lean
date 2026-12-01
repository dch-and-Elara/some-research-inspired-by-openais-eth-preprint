import ReadTwoFamilies

namespace WidthPaper.ReadTwo

open CopyParity (Cube Bit project AgreesOutside)
open scoped Classical

def clauseEval {n : Nat} (c : Clause n) (a : Cube (Fin n)) : Bool :=
  c.any (fun l => l.eval a)

def clausesEval {n : Nat} (cs : List (Clause n)) (a : Cube (Fin n)) : Bool :=
  cs.all (fun c => clauseEval c a)

def visible {n : Nat} (loc : Slots (Fin n)) (c : Clause n) : Prop :=
  ∀ l ∈ c, (loc l.index).isSome

def clauseTable {n : Nat} (loc : Slots (Fin n)) (c : Clause n) : Table :=
  fun r => clauseEval c (assign loc (fun _ => false) r)

theorem eval_eq_of_agree {n : Nat} (c : Clause n) (a b : Cube (Fin n))
    (h : ∀ l ∈ c, a l.index = b l.index) : clauseEval c a = clauseEval c b := by
  apply Bool.eq_iff_iff.mpr
  simp only [clauseEval, List.any_eq_true]
  constructor
  · rintro ⟨l, hl, he⟩
    exact ⟨l, hl, by simpa only [Literal.eval, ← h l hl] using he⟩
  · rintro ⟨l, hl, he⟩
    exact ⟨l, hl, by simpa only [Literal.eval, h l hl] using he⟩

theorem hosted_clause {n : Nat} (loc : Slots (Fin n)) (c : Clause n) (hc : visible loc c) :
    Hosted loc (clauseEval c) (clauseTable loc c) := by
  intro a r
  apply eval_eq_of_agree
  intro l hl
  have h := hc l hl
  cases e : loc l.index <;> simp [assign, e] at h ⊢

theorem outside_clause {n : Nat} (loc : Slots (Fin n)) (c : Clause n)
    (hc : visible loc c) (S : Finset (Fin n)) (hs : Detached loc S) :
    Independent (fun a => bit (clauseEval c a)) S := by
  intro a b hab
  apply congrArg bit
  apply eval_eq_of_agree
  intro l hl
  apply hab
  intro hm
  simpa [hs l.index hm] using hc l hl

theorem new_irrelevant {n : Nat} (cs : List (Clause n)) (v : Fin n)
    (hv : ∀ c ∈ cs, ∀ l ∈ c, l.index ≠ v) :
    Irrelevant (fun a => bit (clausesEval cs a)) v := by
  intro a b
  apply congrArg bit
  apply Bool.eq_iff_iff.mpr
  simp only [clausesEval, List.all_eq_true]
  have e (c) (hc : c ∈ cs) : clauseEval c (Function.update a v b) = clauseEval c a := by
    exact eval_eq_of_agree c _ _ (fun l hl => Function.update_of_ne (hv c hc l hl) _ _)
  exact ⟨fun h c hc => e c hc ▸ h c hc, fun h c hc => (e c hc).symm ▸ h c hc⟩

theorem add_clause_family {n : Nat} (cs : List (Clause n)) (c : Clause n)
    (S : Finset (Fin n)) (loc : Slots (Fin n)) (hc : visible loc c) (hs : Detached loc S) :
    (family (fun a => bit (clausesEval cs a)) S loc).image
        (fun q r => q r && clauseTable loc c r) =
      family (fun a => bit (clausesEval (c :: cs) a)) S loc := by
  rw [clause_family _ _ _ _ _ (outside_clause loc c hc S hs) (hosted_clause loc c hc)]
  simp only [clausesEval, List.all_cons, bit_and, mul_comm]

def RawEvent.encode {n : Nat} (loc : Slots (Fin n)) : RawEvent n → Event
  | .introduce _ j => .introduce j
  | .clause c => .clause (clauseTable loc c)
  | .forget _ j => .forget j

def RawEvent.update {n : Nat} (loc : Slots (Fin n)) : RawEvent n → Slots (Fin n)
  | .introduce v j => Function.update loc v (some j)
  | .clause _ => loc
  | .forget v _ => Function.update loc v none

def encodeEvents {n : Nat} (loc : Slots (Fin n)) : List (RawEvent n) → List Event
  | [] => []
  | e :: es => e.encode loc :: encodeEvents (e.update loc) es

/-- Semantic bookkeeping for a generated event list, independent of any target,
budget, or truth-table answer. -/
structure Context (n : Nat) where
  loc : Slots (Fin n)
  closed : Finset (Fin n)
  clauses : List (Clause n)

def Context.empty (n : Nat) : Context n :=
  ⟨fun _ => none, ∅, []⟩

def Context.advance {n : Nat} (s : Context n) (e : RawEvent n) : Context n :=
  match e with
  | .introduce _ _ => { s with loc := e.update s.loc }
  | .clause c => { s with clauses := c :: s.clauses }
  | .forget v _ => { s with loc := e.update s.loc, closed := insert v s.closed }

def Context.Legal {n : Nat} (s : Context n) : RawEvent n → Prop
  | .introduce v j => s.loc v = none ∧ Vacant s.loc j ∧ v ∉ s.closed ∧
      ∀ c ∈ s.clauses, ∀ l ∈ c, l.index ≠ v
  | .clause c => visible s.loc c
  | .forget v j => s.loc v = some j ∧ v ∉ s.closed

def Context.Invariant {n : Nat} (s : Context n) : Prop :=
  Different s.loc ∧ Detached s.loc s.closed

theorem empty_invariant (n : Nat) : (Context.empty n).Invariant :=
  ⟨fun h _ => Option.noConfusion h, fun _ h => False.elim (Finset.notMem_empty _ h)⟩

theorem advance_invariant {n : Nat} {s : Context n} {e : RawEvent n}
    (hs : s.Invariant) (he : s.Legal e) : (s.advance e).Invariant := by
  obtain ⟨hd,hc⟩ := hs
  cases e with
  | clause => exact ⟨hd,hc⟩
  | introduce v j =>
    obtain ⟨_,hv,hn,_⟩ := he
    constructor
    · intro a b k ha hb
      change Function.update s.loc v (some j) a = some k at ha
      change Function.update s.loc v (some j) b = some k at hb
      by_cases ea : a = v <;> by_cases eb : b = v
      · exact ea.trans eb.symm
      · subst a
        simp only [Function.update_self, Option.some.injEq] at ha
        exact False.elim (hv b (by simpa [Function.update_of_ne eb, ← ha] using hb))
      · subst b
        simp only [Function.update_self, Option.some.injEq] at hb
        exact False.elim (hv a (by simpa [Function.update_of_ne ea, ← hb] using ha))
      · exact hd (by simpa only [Function.update_of_ne ea] using ha)
          (by simpa only [Function.update_of_ne eb] using hb)
    · intro a ha
      change Function.update s.loc v (some j) a = none
      have ne : a ≠ v := fun e => hn (e ▸ ha)
      simpa only [Function.update_of_ne ne] using hc a ha
  | forget v j =>
    constructor
    · intro a b k ha hb
      change Function.update s.loc v none a = some k at ha
      change Function.update s.loc v none b = some k at hb
      have ea : a ≠ v := by intro e; subst a; simp at ha
      have eb : b ≠ v := by intro e; subst b; simp at hb
      exact hd (by simpa only [Function.update_of_ne ea] using ha)
        (by simpa only [Function.update_of_ne eb] using hb)
    · intro a ha
      change a ∈ insert v s.closed at ha
      change Function.update s.loc v none a = none
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp
      · by_cases e : a = v
        · subst a
          simp
        · simpa only [Function.update_of_ne e] using hc a ha

noncomputable def Context.key {n : Nat} (s : Context n) (S : Finset (Fin n)) : Key :=
  (family (fun a => bit (clausesEval s.clauses a)) S s.loc, S.Nonempty |> decide)

theorem transition_introduce {n : Nat} {s : Context n} {S : Finset (Fin n)}
    {v : Fin n} {j : Fin 3} (h : s.Legal (.introduce v j)) :
    transitions (.introduce j) (s.key S) = [((s.advance (.introduce v j)).key S, 0)] := by
  obtain ⟨hv,hj,_,hf⟩ := h
  simp only [transitions, Context.key, Context.advance, RawEvent.update]
  rw [introduce_family _ _ _ _ _ hv hj (new_irrelevant _ _ hf)]

theorem transition_clause {n : Nat} {s : Context n} {S : Finset (Fin n)} {c : Clause n}
    (hs : s.Invariant) (h : s.Legal (.clause c)) (hS : S ⊆ s.closed) :
    transitions (.clause (clauseTable s.loc c)) (s.key S) =
      [((s.advance (.clause c)).key S, 0)] := by
  simp only [transitions, Context.key, Context.advance]
  rw [add_clause_family _ _ _ _ h (fun v hv => hs.2 v (hS hv))]

theorem transition_forget {n : Nat} {s : Context n} {S : Finset (Fin n)}
    {v : Fin n} {j : Fin 3} (hs : s.Invariant) (h : s.Legal (.forget v j)) (hS : S ⊆ s.closed) :
    transitions (.forget j) (s.key S) =
      [((s.advance (.forget v j)).key S, 0), ((s.advance (.forget v j)).key (insert v S), 1)] := by
  have hv : v ∉ S := fun hv => h.2 (hS hv)
  simp only [transitions, Context.key, Context.advance, RawEvent.update]
  rw [external_family _ _ _ _ _ h.1 hs.1, selected_family _ _ _ _ _ h.1 hs.1 hv]
  simp

#print axioms advance_invariant
#print axioms transition_introduce
#print axioms transition_clause
#print axioms transition_forget

end WidthPaper.ReadTwo

