import ReadTwoPlacement

namespace WidthPaper.ReadTwo

def ArityOK {n : Nat} (cs : List (Clause n)) : Prop :=
  ∀ c ∈ cs, c.length ≤ 2

def OccurrenceOK {n : Nat} (cs : List (Clause n)) : Prop :=
  ∀ v, (incidences cs).count v ≤ 2

def TipOK {n : Nat} (cs : List (Clause n)) : Cursor n → Prop
  | .tip a v _ => v ≠ a ∧ (incidences cs).count v ≤ 1
  | _ => True

structure SweepOK {n : Nat} (s : Context n) (q : Cursor n) (cs : List (Clause n)) : Prop where
  location : s.loc = q.loc
  invariant : s.Invariant
  placed : WellPlaced s cs
  arity : ArityOK cs
  count : OccurrenceOK cs
  tip : TipOK cs q

theorem preserve_arity {n : Nat} {cs rest : List (Clause n)} {c : Clause n}
    (h : ArityOK cs) (p : cs.Perm (c :: rest)) : ArityOK rest :=
  fun d hd => h d (p.mem_iff.mpr (List.mem_cons_of_mem _ hd))

theorem incidence_split {n : Nat} {cs rest : List (Clause n)} {c : Clause n}
    (p : cs.Perm (c :: rest)) (v : Fin n) :
    (incidences cs).count v = (c.map Literal.index).count v + (incidences rest).count v := by
  have hh := (p.flatMap_right (List.map Literal.index)).count_eq v
  simpa only [incidences,List.flatMap_cons,List.count_append] using hh

theorem preserve_occurrence {n : Nat} {cs rest : List (Clause n)} {c : Clause n}
    (h : OccurrenceOK cs) (p : cs.Perm (c :: rest)) : OccurrenceOK rest := by
  intro v
  have hc := h v
  have he := incidence_split p v
  omega

theorem tip_from_fresh {n : Nat} {cs rest : List (Clause n)} {c : Clause n}
    (h : OccurrenceOK cs) (p : cs.Perm (c :: rest)) {v : Fin n}
    (hv : ∃ l ∈ c, l.index = v) : (incidences rest).count v ≤ 1 := by
  obtain ⟨l,hl,rfl⟩ := hv
  have hc := h l.index
  have hs := incidence_split p l.index
  have hpos := count_of_literal hl
  omega

def measure {n : Nat} (q : Cursor n) (cs : List (Clause n)) : Nat :=
  3*cs.length + q.rank

theorem consumed_decreases {n : Nat} {q q' : Cursor n}
    {cs rest : List (Clause n)} {c : Clause n} (p : cs.Perm (c :: rest)) :
    measure q' rest < measure q cs := by
  have hf := p.length_eq
  have hr : q'.rank ≤ 2 := by cases q' <;> simp [Cursor.rank]
  unfold measure
  simp only [List.length_cons] at hf
  omega

theorem fold_move {A : Type} (prior : List A) {c : A} {cs rest : List A}
    (p : cs.Perm (c :: rest)) : ((c :: prior) ++ rest).Perm (prior ++ cs) :=
  List.perm_middle.symm.trans (p.symm.append_left prior)

structure Chunk {n : Nat} (s : Context n) (cs : List (Clause n))
    (es : List (RawEvent n)) (q' : Cursor n) (rest : List (Clause n)) where
  finish : Context n
  trace : ValidTrace s es finish
  ready : SweepOK finish q' rest
  permutation : (finish.clauses ++ rest).Perm (s.clauses ++ cs)

private theorem host_existing {n : Nat} {s : Context n} {q : Cursor n}
    {cs rest : List (Clause n)} {c : Clause n} (ready : SweepOK s q cs)
    (p : cs.Perm (c :: rest)) (visibleHere : visible q.loc c) :
    let t := s.advance (.clause c)
    s.Legal (.clause c) ∧ WellPlaced t rest ∧ t.Invariant := by
  have he : s.Legal (.clause c) := by change visible s.loc c; rw [ready.location]; exact visibleHere
  exact ⟨he, ready.placed.afterHost c he p, advance_invariant ready.invariant he⟩

private theorem intro_fresh {n : Nat} {s : Context n} {q : Cursor n}
    {cs rest : List (Clause n)} {c : Clause n} (ready : SweepOK s q cs)
    (p : cs.Perm (c :: rest)) {u : Fin n} (e : newVariable q c = some u)
    {j : Fin 3} (openSlot : Vacant q.loc j) :
    s.Legal (.introduce u j) := by
  obtain ⟨hf,l,hl,eq⟩ := newVariable_some e
  have hc := p.mem_iff.mpr (List.mem_cons_self ..)
  have hm : u ∈ incidences cs := eq ▸ member_incidence hc hl
  exact ready.placed.introLegal ((congrFun ready.location u).trans hf) (by simpa only [ready.location] using openSlot) hm

private theorem host_fresh {n : Nat} {s : Context n} {q : Cursor n}
    {cs rest : List (Clause n)} {c : Clause n} (ready : SweepOK s q cs)
    (p : cs.Perm (c :: rest)) {u v : Fin n} (e : newVariable q c = some u)
    (hMeet : containsVar v c = true) (hLive : (q.loc v).isSome) {j : Fin 3} :
    (s.advance (.introduce u j)).Legal (.clause c) := by
  have hc := ready.arity c (p.mem_iff.mpr (List.mem_cons_self ..))
  change visible (Function.update s.loc u (some j)) c
  rw [ready.location]
  exact newVariable_visible e hc hMeet hLive j

noncomputable def certifyAnchor {n : Nat} {s : Context n} {a : Fin n}
    {cs rest : List (Clause n)} {c : Clause n} (ready : SweepOK s (.anchor a) cs)
    (p : cs.Perm (c :: rest)) (hMeet : containsVar a c = true) :
    Chunk s cs (anchorClause a c).1 (anchorClause a c).2 rest := by
  classical
  have HA := preserve_arity ready.arity p
  have HC := preserve_occurrence ready.count p
  cases e : newVariable (.anchor a) c with
  | none =>
    obtain ⟨legal,placed,inv⟩ := host_existing ready p (newVariable_none e)
    let t := s.advance (.clause c)
    have tr : ValidTrace s [.clause c] t := .cons legal (.nil t)
    have r : SweepOK t (.anchor a) rest := ⟨ready.location,inv,placed,HA,HC,trivial⟩
    simpa only [anchorClause,e] using
      (⟨t,tr,r,fold_move s.clauses p⟩ : Chunk s cs [.clause c] (.anchor a) rest)
  | some u =>
    have hu := newVariable_some e
    have ne : u ≠ a := by
      intro eq
      subst u
      rw [Cursor.anchor_live] at hu
      exact Option.noConfusion hu.1
    let t₀ := s.advance (.introduce u (sideSlot false))
    let t := t₀.advance (.clause c)
    have hi := intro_fresh ready p e (Cursor.anchor_vacant a false)
    have hl := host_fresh ready p e hMeet (by simp [Cursor.anchor_live]) (j := sideSlot false)
    have inv := advance_invariant (advance_invariant ready.invariant hi) hl
    have placed := (ready.placed.afterIntro u (sideSlot false)).afterHost c hl p
    have loc : t.loc = (Cursor.tip a u false).loc := by
      change Function.update s.loc u (some (sideSlot false)) = _
      rw [ready.location, Cursor.push_tip ne]
    have r : SweepOK t (.tip a u false) rest :=
      ⟨loc,inv,placed,HA,HC,⟨ne,tip_from_fresh ready.count p hu.2⟩⟩
    have tr : ValidTrace s [.introduce u (sideSlot false), .clause c] t :=
      .cons hi (.cons hl (.nil t))
    simpa only [anchorClause,e] using
      (⟨t,tr,r,fold_move s.clauses p⟩ :
        Chunk s cs [.introduce u (sideSlot false), .clause c] (.tip a u false) rest)

noncomputable def certifyTip {n : Nat} {s : Context n} {a v : Fin n} {b : Bool}
    {cs rest : List (Clause n)} {c : Clause n} (ready : SweepOK s (.tip a v b) cs)
    (h : pluck (containsVar v) cs = some (c,rest)) :
    Chunk s cs (tipClause a v b c).1 (tipClause a v b c).2 rest := by
  classical
  obtain ⟨hMeet,p⟩ := pluck_some h
  obtain ⟨ne,one⟩ := ready.tip
  have done : v ∉ incidences rest := pluck_consumes_tip h one
  have HA := preserve_arity ready.arity p
  have HC := preserve_occurrence ready.count p
  have hv : s.loc v = some (sideSlot b) := (congrFun ready.location v).trans (Cursor.tip_live ne b)
  cases e : newVariable (.tip a v b) c with
  | none =>
    obtain ⟨hl,p₀,i₀⟩ := host_existing ready p (newVariable_none e)
    let t₀ := s.advance (.clause c)
    let t := t₀.advance (.forget v (sideSlot b))
    have hf := placed_forget_legal (s := t₀) hv i₀.2
    have tr : ValidTrace s [.clause c,.forget v (sideSlot b)] t := .cons hl (.cons hf (.nil t))
    have loc : t.loc = (Cursor.anchor a).loc := by
      change Function.update s.loc v none = _
      rw [ready.location, Cursor.pop_tip ne]
    have r : SweepOK t (.anchor a) rest :=
      ⟨loc,advance_invariant i₀ hf,p₀.afterForget v (sideSlot b) done,HA,HC,trivial⟩
    simpa only [tipClause,e] using
      (⟨t,tr,r,fold_move s.clauses p⟩ : Chunk s cs [.clause c,.forget v (sideSlot b)] (.anchor a) rest)
  | some u =>
    have hu := newVariable_some e
    have ua : u ≠ a := by
      intro eq
      subst u
      simp [Cursor.loc] at hu
    have uv : u ≠ v := by
      intro eq
      subst u
      rw [Cursor.tip_live ne b] at hu
      exact Option.noConfusion hu.1
    let j := sideSlot (!b)
    let t₁ := s.advance (.introduce u j)
    let t₀ := t₁.advance (.clause c)
    let t := t₀.advance (.forget v (sideSlot b))
    have hi := intro_fresh ready p e (Cursor.tip_vacant a v b)
    have hl := host_fresh ready p e hMeet (by simp [Cursor.tip_live ne b]) (j := j)
    have i₀ := advance_invariant (advance_invariant ready.invariant hi) hl
    have p₀ := (ready.placed.afterIntro u j).afterHost c hl p
    have hv' : t₀.loc v = some (sideSlot b) := by
      change Function.update s.loc u (some j) v = _
      simpa only [Function.update_of_ne (Ne.symm uv)] using hv
    have hf := placed_forget_legal hv' i₀.2
    have loc : t.loc = (Cursor.tip a u (!b)).loc := by
      change Function.update (Function.update s.loc u (some j)) v none = _
      rw [ready.location, Cursor.replace_tip ne ua uv]
    have tr : ValidTrace s [.introduce u j,.clause c,.forget v (sideSlot b)] t :=
      .cons hi (.cons hl (.cons hf (.nil t)))
    have r : SweepOK t (.tip a u (!b)) rest :=
      ⟨loc,advance_invariant i₀ hf,p₀.afterForget v (sideSlot b) done,HA,HC,
        ⟨ua,tip_from_fresh ready.count p hu.2⟩⟩
    simpa only [tipClause,e] using
      (⟨t,tr,r,fold_move s.clauses p⟩ :
        Chunk s cs [.introduce u j,.clause c,.forget v (sideSlot b)] (.tip a u (!b)) rest)

#print axioms certifyAnchor
#print axioms certifyTip

end WidthPaper.ReadTwo

