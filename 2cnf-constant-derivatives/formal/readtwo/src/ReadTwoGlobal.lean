import ReadTwoTrace

namespace WidthPaper.ReadTwo

open CopyParity (Cube Bit project)
open scoped Classical

inductive ValidTrace {n : Nat} : Context n → List (RawEvent n) → Context n → Prop
  | nil (s) : ValidTrace s [] s
  | cons {s e es t} : s.Legal e → ValidTrace (s.advance e) es t → ValidTrace s (e :: es) t

theorem ValidTrace.closed_mono {n : Nat} {s t : Context n} {es}
    (h : ValidTrace s es t) : s.closed ⊆ t.closed := by
  induction h with
  | nil => exact Finset.Subset.rfl
  | @cons s e es t he ht ih =>
    apply Finset.Subset.trans _ ih
    cases e with
    | introduce => exact Finset.Subset.rfl
    | clause => exact Finset.Subset.rfl
    | forget => exact Finset.subset_insert _ _

theorem expand_append (e : Event) (xs ys : Frontier) :
    expand e (xs ++ ys) = expand e xs ++ expand e ys := by
  simp [expand]

theorem exhaustive_append (es : List Event) (xs ys : Frontier) :
    exhaustive es (xs ++ ys) = exhaustive es xs ++ exhaustive es ys := by
  induction es generalizing xs ys with
  | nil => rfl
  | cons e es ih => rw [exhaustive, expand_append, ih, exhaustive, exhaustive]

def Meets {n : Nat} (old : Finset (Fin n)) (S T : Finset (Fin n)) : Prop :=
  ∀ v ∈ old, v ∈ T ↔ v ∈ S

/-- Exact uncompressed histories choose each forgotten variable once. -/
theorem exhaustive_trace {n : Nat} {s t : Context n} {es : List (RawEvent n)}
    (trace : ValidTrace s es t) (inv : s.Invariant) (S : Finset (Fin n))
    (hS : S ⊆ s.closed) (key : Key) (cost : Nat) :
    (key,cost) ∈ exhaustive (encodeEvents s.loc es) [(s.key S,S.card)] ↔
      ∃ T : Finset (Fin n), T ⊆ t.closed ∧ Meets s.closed S T ∧
        key = t.key T ∧ cost = T.card := by
  induction trace generalizing S with
  | nil s₀ =>
    simp only [encodeEvents, exhaustive, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨S,hS,fun _ _ => Iff.rfl,rfl,rfl⟩
    · rintro ⟨T,hT,hmeet,hk,hc⟩
      have hm : T = S := Finset.ext fun v => by
        by_cases hv : v ∈ s₀.closed
        · exact hmeet v hv
        · exact iff_of_false (fun ht => hv (hT ht)) (fun hs => hv (hS hs))
      exact ⟨hm ▸ hk, hm ▸ hc⟩
  | @cons s e es t he tail ih =>
    have hinv := advance_invariant inv he
    cases e with
    | introduce v j =>
      simp only [encodeEvents, exhaustive, expand, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, RawEvent.encode, transition_introduce he, List.map_cons,
        List.map_nil, Nat.add_zero]
      exact ih hinv S hS
    | clause c =>
      simp only [encodeEvents, exhaustive, expand, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, RawEvent.encode, transition_clause inv he hS, List.map_cons,
        List.map_nil, Nat.add_zero]
      exact ih hinv S hS
    | forget v j =>
      have hv : v ∉ S := fun hm => he.2 (hS hm)
      have hS' : S ⊆ (s.advance (.forget v j)).closed :=
        hS.trans (Finset.subset_insert _ _)
      have hI : insert v S ⊆ (s.advance (.forget v j)).closed :=
        Finset.insert_subset_insert _ hS
      simp only [encodeEvents, exhaustive, expand, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, RawEvent.encode, transition_forget inv he hS, List.map_cons,
        List.map_nil, Nat.add_zero, ← Finset.card_insert_of_notMem hv]
      have hloc : RawEvent.update s.loc (.forget v j) = (s.advance (.forget v j)).loc := rfl
      simp only [hloc]
      rw [show [((s.advance (.forget v j)).key S,S.card),
                ((s.advance (.forget v j)).key (insert v S),(insert v S).card)] =
          [((s.advance (.forget v j)).key S,S.card)] ++
          [((s.advance (.forget v j)).key (insert v S),(insert v S).card)] from rfl,
        exhaustive_append, List.mem_append, ih hinv S hS', ih hinv (insert v S) hI]
      constructor
      · rintro (⟨T,hT,hmeet,hkey,hcost⟩ | ⟨T,hT,hmeet,hkey,hcost⟩)
        · exact ⟨T,hT,fun u hu => hmeet u (Finset.mem_insert_of_mem hu),hkey,hcost⟩
        · refine ⟨T,hT,fun u hu => ?_,hkey,hcost⟩
          have hn : u ≠ v := fun e => he.2 (e ▸ hu)
          simpa only [Finset.mem_insert, hn, false_or] using
            (hmeet u (Finset.mem_insert_of_mem hu))
      · rintro ⟨T,hT,hm,hkey,hcost⟩
        by_cases ht : v ∈ T
        · refine Or.inr ⟨T,hT,fun u hu => ?_,hkey,hcost⟩
          have hmem : u ∈ insert v s.closed := hu
          rcases Finset.mem_insert.mp hmem with rfl | hmem
          · simp [ht]
          · have hn : u ≠ v := fun e => he.2 (e ▸ hmem)
            simpa [hn] using hm u hmem
        · refine Or.inl ⟨T,hT,fun u hu => ?_,hkey,hcost⟩
          have hmem : u ∈ insert v s.closed := hu
          rcases Finset.mem_insert.mp hmem with rfl | hmem
          · simp [ht,hv]
          · exact hm u hmem

@[simp] theorem initial_key (n : Nat) :
    (Context.empty n).key ∅ = singletonState true false := by
  apply Prod.ext
  · change (family (fun a => bit (clausesEval [] a)) (∅ : Finset (Fin n)) (fun _ => none)) =
      {fun _ => true}
    ext q
    simp only [family,responseFamily,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
    have h (a : Cube (Fin n)) :
        response (fun a => bit (clausesEval [] a)) ∅ (fun _ => none) a = fun _ => true := by
      funext r
      simp [response, CopyParity.project_empty, clausesEval, bit, toBool]
    exact ⟨fun ⟨a,e⟩ => e.symm.trans (h a), fun e => ⟨fun _ => false,(h _).trans e.symm⟩⟩
  · simp [Context.key, singletonState]

theorem family_root (x : Raw2CNF) (s : Context x.n)
    (hLoc : ∀ v, s.loc v = none) (hClauses : s.clauses.Perm x.clauses)
    (S : Finset (Fin x.n)) (target : Bool) :
    s.key S = singletonState target true ↔
      S.Nonempty ∧ ∀ a, x.derivative S a = bit target := by
  have eval_eq (a : Cube (Fin x.n)) : clausesEval s.clauses a = x.eval a := by
    apply Bool.eq_iff_iff.mpr
    simp only [clausesEval, Raw2CNF.eval, List.all_eq_true, clauseEval]
    exact ⟨fun h c hc => h c (hClauses.mem_iff.mpr hc),
      fun h c hc => h c (hClauses.mem_iff.mp hc)⟩
  have row_eq (a : Cube (Fin x.n)) (r : Row) :
      response (fun a => bit (clausesEval s.clauses a)) S s.loc a r =
        toBool (x.derivative S a) := by
    have e : assign s.loc a r = a := by
      funext v
      simp [assign, hLoc v]
    simp only [response, e, eval_eq, raw_derivative_project]
  constructor
  · intro h
    have hb := congrArg Prod.snd h
    refine ⟨of_decide_eq_true hb,fun a => ?_⟩
    have hf := congrArg Prod.fst h
    have hm : response (fun a => bit (clausesEval s.clauses a)) S s.loc a ∈
        (singletonState target true).1 := by
      rw [← hf]
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
    have eq := Finset.mem_singleton.mp hm
    have atZero := congrFun eq (fun _ : Fin 3 => false)
    simpa only [row_eq, bit_toBool] using congrArg bit atZero
  · rintro ⟨hne,ht⟩
    apply Prod.ext
    · ext q
      change q ∈ Finset.univ.image (response _ _ _) ↔ q ∈ {fun _ => target}
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      have e (a : Cube (Fin x.n)) :
          response (fun a => bit (clausesEval s.clauses a)) S s.loc a = (fun _ => target) := by
        funext r
        simp [row_eq, ht a]
      exact ⟨fun ⟨a,ha⟩ => ha.symm.trans (e a),
        fun h => ⟨fun _ => false, (e _).trans h.symm⟩⟩
    · change decide S.Nonempty = true
      exact decide_eq_true hne

theorem trace_dp_iff {x : Raw2CNF} {es : List (RawEvent x.n)} {s : Context x.n}
    (trace : ValidTrace (Context.empty x.n) es s)
    (hLoc : ∀ v, s.loc v = none) (hClauses : s.clauses.Perm x.clauses) (target : Bool) :
    Affordable (run (encodeEvents (Context.empty x.n).loc es) initial)
        (singletonState target true) x.budget ↔
      ∃ S : Finset (Fin x.n), S ⊆ s.closed ∧ S.Nonempty ∧ S.card ≤ x.budget ∧
        ∀ a, x.derivative S a = bit target := by
  rw [dp_decision_iff]
  have ih (cost : Nat) :
      (singletonState target true,cost) ∈
          exhaustive (encodeEvents (Context.empty x.n).loc es) initial ↔
        ∃ T : Finset (Fin x.n), T ⊆ s.closed ∧
          singletonState target true = s.key T ∧ cost = T.card := by
    have h := exhaustive_trace trace (empty_invariant _) ∅ (Finset.empty_subset _) (singletonState target true) cost
    simp only [initial_key, Finset.card_empty] at h
    simpa only [Meets, Context.empty, Finset.notMem_empty, false_implies, implies_true,
      true_and, initial] using h
  constructor
  · rintro ⟨cost,hc,hb⟩
    obtain ⟨S,hS,hk,rfl⟩ := (ih cost).mp hc
    obtain ⟨hn,ha⟩ := (family_root x s hLoc hClauses S target).mp hk.symm
    exact ⟨S,hS,hn,hb,ha⟩
  · rintro ⟨S,hS,hn,hb,ha⟩
    exact ⟨S.card,(ih _).mpr ⟨S,hS,((family_root x s hLoc hClauses S target).mpr
      ⟨hn,ha⟩).symm,rfl⟩,hb⟩

#print axioms exhaustive_trace
#print axioms family_root
#print axioms trace_dp_iff

end WidthPaper.ReadTwo

