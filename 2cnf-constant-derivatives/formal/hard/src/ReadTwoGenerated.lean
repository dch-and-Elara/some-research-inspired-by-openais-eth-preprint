import ReadTwoChunks

namespace WidthPaper.ReadTwo

noncomputable def certifyStep {n : Nat} {s : Context n} {q q' : Cursor n} {cs rest : List (Clause n)}
    {es : List (RawEvent n)} (ready : SweepOK s q cs) (h : sweepStep q cs = some (es,q',rest)) :
    Chunk s cs es q' rest := by
  classical
  cases q with
  | idle =>
    cases cs with
    | nil => simp [sweepStep] at h
    | cons c cs =>
      cases c with
      | nil =>
        simp only [sweepStep,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        have vis : visible s.loc ([] : Clause n) := by simp [visible]
        let t := s.advance (.clause [])
        exact ⟨t,.cons vis (.nil t),
          ⟨ready.location,advance_invariant ready.invariant vis,
            ready.placed.afterHost [] vis (List.Perm.refl _),
            preserve_arity ready.arity (List.Perm.refl _),
            preserve_occurrence ready.count (List.Perm.refl _),trivial⟩,
          fold_move s.clauses (List.Perm.refl _)⟩
      | cons l ls =>
        cases e : anchorClause l.index (l :: ls) with
        | mk events next =>
          simp only [sweepStep, e, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          let t := s.advance (.introduce l.index 0)
          have he : s.loc l.index = none := by rw [ready.location]; rfl
          have hv : Vacant s.loc 0 := by rw [ready.location]; intro u; simp [Cursor.loc]
          have hm : l.index ∈ incidences ((l :: ls) :: cs) :=
            member_incidence (List.mem_cons_self ..) (List.mem_cons_self ..)
          have legal := ready.placed.introLegal he hv hm
          have hloc : t.loc = (Cursor.anchor l.index).loc := by
            change Function.update s.loc l.index (some 0) = _
            rw [ready.location, Cursor.push_anchor]
          have r : SweepOK t (.anchor l.index) ((l :: ls) :: cs) :=
            ⟨hloc,advance_invariant ready.invariant legal,
              ready.placed.afterIntro l.index 0,ready.arity,ready.count,trivial⟩
          have hc : containsVar l.index (l::ls) = true :=
            containsVar_spec.mpr ⟨l,List.mem_cons_self ..,rfl⟩
          have cert := certifyAnchor r (List.Perm.refl _) hc
          rw [e] at cert
          exact ⟨cert.finish,.cons legal cert.trace,cert.ready,cert.permutation⟩
  | anchor a =>
    cases e : pluck (containsVar a) cs with
    | none =>
      simp only [sweepStep,e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      have hv : s.loc a = some 0 := by rw [ready.location,Cursor.anchor_live]
      have legal := placed_forget_legal hv ready.invariant.2
      let t := s.advance (.forget a 0)
      have loc : t.loc = (Cursor.idle : Cursor n).loc := by
        change Function.update s.loc a none = _
        rw [ready.location, Cursor.pop_anchor]
      exact ⟨t,.cons legal (.nil t),⟨loc,advance_invariant ready.invariant legal,
        ready.placed.afterForget a 0 (pluck_none_no_incidence e),
        ready.arity,ready.count,trivial⟩, List.Perm.refl _⟩
    | some cr =>
      obtain ⟨c,rs⟩ := cr
      cases f : anchorClause a c with
      | mk events next =>
        simp only [sweepStep,e,f,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        have hp := pluck_some e
        have cert := certifyAnchor ready hp.2 hp.1
        rwa [f] at cert
  | tip a v b =>
    cases e : pluck (containsVar v) cs with
    | none =>
      simp only [sweepStep,e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      have ne : v ≠ a := ready.tip.1
      have hv : s.loc v = some (sideSlot b) := by
        rw [ready.location,Cursor.tip_live ne]
      have legal := placed_forget_legal hv ready.invariant.2
      let t := s.advance (.forget v (sideSlot b))
      have loc : t.loc = (Cursor.anchor a).loc := by
        change Function.update s.loc v none = _
        rw [ready.location, Cursor.pop_tip ne]
      exact ⟨t,.cons legal (.nil t),⟨loc,advance_invariant ready.invariant legal,
        ready.placed.afterForget v (sideSlot b) (pluck_none_no_incidence e),
        ready.arity,ready.count,trivial⟩, List.Perm.refl _⟩
    | some cr =>
      obtain ⟨c,rs⟩ := cr
      cases f : tipClause a v b c with
      | mk events next =>
        simp only [sweepStep,e,f,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        have cert := certifyTip ready e
        rwa [f] at cert

theorem sweepStep_decreases {n : Nat} {q q' : Cursor n} {cs rest : List (Clause n)}
    {es : List (RawEvent n)} (h : sweepStep q cs = some (es,q',rest)) :
    measure q' rest < measure q cs := by
  cases q with
  | idle =>
    cases cs with
    | nil => simp [sweepStep] at h
    | cons c cs =>
      cases c with
      | nil =>
        simp [sweepStep] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact consumed_decreases (List.Perm.refl _)
      | cons l ls =>
        cases e : anchorClause l.index (l :: ls) with
        | mk events next =>
          simp [sweepStep, e] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          exact consumed_decreases (List.Perm.refl _)
  | anchor a =>
    cases e : pluck (containsVar a) cs with
    | none =>
      simp [sweepStep,e] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      simp [measure,Cursor.rank]
    | some cr =>
      obtain ⟨c,rs⟩ := cr
      cases f : anchorClause a c with
      | mk events next =>
        simp [sweepStep,e,f] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact consumed_decreases (pluck_some e).2
  | tip a v b =>
    cases e : pluck (containsVar v) cs with
    | none =>
      simp [sweepStep,e] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      simp [measure,Cursor.rank]
    | some cr =>
      obtain ⟨c,rs⟩ := cr
      cases f : tipClause a v b c with
      | mk events next =>
        simp [sweepStep,e,f] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact consumed_decreases (pluck_some e).2

theorem sweepStep_done {n : Nat} {q : Cursor n} {cs : List (Clause n)}
    (h : sweepStep q cs = none) : q = .idle ∧ cs = [] := by
  cases q with
  | idle =>
    cases cs with
    | nil => simp
    | cons c cs =>
      cases c with
      | nil => simp [sweepStep] at h
      | cons l ls => cases e : anchorClause l.index (l :: ls); simp [sweepStep,e] at h
  | anchor a =>
    cases e : pluck (containsVar a) cs with
    | none => simp [sweepStep,e] at h
    | some cr =>
      obtain ⟨c,rs⟩ := cr
      cases e' : anchorClause a c; simp [sweepStep,e,e'] at h
  | tip a v b =>
    cases e : pluck (containsVar v) cs with
    | none => simp [sweepStep,e] at h
    | some cr =>
      obtain ⟨c,rs⟩ := cr
      cases e' : tipClause a v b c; simp [sweepStep,e,e'] at h

theorem sweep_verified {n : Nat} (fuel : Nat) (q : Cursor n) (cs : List (Clause n))
    (s : Context n) (ready : SweepOK s q cs) (h : measure q cs < fuel) :
    ∃ t : Context n, ValidTrace s (sweep fuel q cs) t ∧ SweepOK t .idle [] ∧
      t.clauses.Perm (s.clauses ++ cs) := by
  induction fuel generalizing q cs s with
  | zero => omega
  | succ fuel ih =>
    cases he : sweepStep q cs with
    | none =>
      obtain ⟨rfl,rfl⟩ := sweepStep_done he
      exact ⟨s,by simp only [sweep,he]; exact .nil s,ready,by simp⟩
    | some cr =>
      obtain ⟨es,q',rs⟩ := cr
      let cert := certifyStep ready he
      obtain ⟨t,tr,ok,hp⟩ := ih q' rs cert.finish cert.ready
        (by have hd := sweepStep_decreases he; omega)
      exact ⟨t,by simpa only [sweep,he] using cert.trace.append tr,ok,hp.trans cert.permutation⟩

theorem rawEvents_verified {x : Raw2CNF} (h : x.ReadTwo) :
    ∃ t : Context x.n, ValidTrace (Context.empty x.n) (rawEvents x) t ∧
      (∀ v, t.loc v = none) ∧ t.clauses.Perm x.clauses ∧ x.used ⊆ t.closed := by
  have rd : SweepOK (Context.empty x.n) .idle x.clauses :=
    ⟨rfl,empty_invariant _,placed_initial x,x.arity,h,trivial⟩
  obtain ⟨t,tr,ok,hp⟩ := sweep_verified (3*x.clauses.length+1) .idle x.clauses
    (Context.empty x.n) rd (by simp [measure,Cursor.rank])
  have hloc : ∀ v, t.loc v = none := fun v => congrFun ok.location v
  have hperm : t.clauses.Perm x.clauses := by simpa [Context.empty] using hp
  refine ⟨t,tr,hloc,hperm,?_⟩
  intro v hv
  have hm : v ∈ incidences x.clauses := List.mem_toFinset.mp hv
  obtain ⟨c,hc,he⟩ := mem_incidences.mp hm
  obtain ⟨l,hl,el⟩ := containsVar_spec.mp he
  have hin := ok.placed.processed c (hperm.mem_iff.mpr hc) l hl
  simp only [hloc, Option.isSome_none, Bool.false_eq_true, false_or, el] at hin
  exact hin

#print axioms rawEvents_verified

end WidthPaper.ReadTwo

