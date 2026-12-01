import ReadTwoSweep
import ReadTwoTrace

namespace WidthPaper.ReadTwo

def incidences {n : Nat} (cs : List (Clause n)) : List (Fin n) :=
  cs.flatMap (List.map Literal.index)

theorem mem_incidences {n : Nat} {cs : List (Clause n)} {v : Fin n} :
    v ∈ incidences cs ↔ ∃ c ∈ cs, containsVar v c = true := by
  simp only [incidences, List.mem_flatMap, List.mem_map, containsVar_spec]

theorem counts_after_pluck {n : Nat} {v : Fin n} {cs rest : List (Clause n)}
    {c : Clause n} (h : pluck (containsVar v) cs = some (c,rest)) (u : Fin n) :
    (incidences cs).count u = (c.map Literal.index).count u + (incidences rest).count u := by
  have hp := (List.Perm.flatMap_right (List.map Literal.index) (pluck_some h).2).count_eq u
  simpa only [incidences, List.flatMap_cons, List.count_append] using hp

theorem count_of_literal {n : Nat} {c : Clause n} {l : Literal n} (h : l ∈ c) :
    1 ≤ (c.map Literal.index).count l.index :=
  List.count_pos_iff.mpr (List.mem_map_of_mem h)

theorem pluck_consumes_tip {n : Nat} {v : Fin n} {cs rest : List (Clause n)}
    {c : Clause n} (h : pluck (containsVar v) cs = some (c,rest))
    (hv : (incidences cs).count v ≤ 1) : v ∉ incidences rest := by
  obtain ⟨l,hl,eq⟩ := containsVar_spec.mp (pluck_some h).1
  have ho := eq ▸ count_of_literal hl
  have hsum := counts_after_pluck h v
  exact List.count_eq_zero.mp (by omega)

theorem pluck_none_no_incidence {n : Nat} {v : Fin n} {cs : List (Clause n)}
    (h : pluck (containsVar v) cs = none) : v ∉ incidences cs := by
  intro he
  obtain ⟨c,hc,hm⟩ := mem_incidences.mp he
  rw [pluck_none.mp h c hc] at hm
  contradiction

theorem newVariable_some {n : Nat} {q : Cursor n} {c : Clause n} {u : Fin n}
    (h : newVariable q c = some u) :
    q.loc u = none ∧ ∃ l ∈ c, l.index = u := by
  unfold newVariable at h
  cases e : c.find? (fun l => (q.loc l.index).isNone) with
  | none => simp [e] at h
  | some l =>
    simp only [e,Option.map_some,Option.some.injEq] at h
    subst u
    have hf : (q.loc l.index).isNone = true := List.find?_some
      (p := fun k : Literal n => (q.loc k.index).isNone) e
    exact ⟨Option.isNone_iff_eq_none.mp hf, l, List.mem_of_find?_eq_some e, rfl⟩

theorem newVariable_none {n : Nat} {q : Cursor n} {c : Clause n}
    (h : newVariable q c = none) : visible q.loc c := by
  unfold newVariable at h
  have hnil : c.find? (fun l => (q.loc l.index).isNone) = none := by
    cases e : c.find? (fun l => (q.loc l.index).isNone) <;> simp_all
  intro l hl
  have hh := List.find?_eq_none.mp hnil l hl
  cases he : q.loc l.index <;> simp_all

theorem newVariable_visible {n : Nat} {q : Cursor n} {c : Clause n} {u v : Fin n}
    (he : newVariable q c = some u) (hc : c.length ≤ 2)
    (hv : containsVar v c = true) (hlive : (q.loc v).isSome) (j : Fin 3) :
    visible (Function.update q.loc u (some j)) c := by
  obtain ⟨hu,lu,hlu,elu⟩ := newVariable_some he
  obtain ⟨lv,hlv,elv⟩ := containsVar_spec.mp hv
  have huv : u ≠ v := by
    intro e
    have heq : q.loc v = none := e ▸ hu
    rw [heq] at hlive
    contradiction
  intro l hl
  by_cases ee : l.index = u
  · rw [ee, Function.update_self]
    rfl
  · rw [Function.update_of_ne ee]
    by_contra! hidden
    have hne : l.index ≠ v := by
      intro e
      exact hidden (e ▸ hlive)
    let vs : Finset (Fin n) := {l.index, u, v}
    have sub : vs ⊆ (c.map Literal.index).toFinset := by
      intro z hz
      simp only [vs, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact List.mem_toFinset.mpr (List.mem_map_of_mem hl)
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨lu,hlu,elu⟩)
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨lv,hlv,elv⟩)
    have hthree : vs.card = 3 := by simp [vs, ee, hne, huv]
    have hle := (Finset.card_le_card sub).trans (List.toFinset_card_le (c.map Literal.index))
    rw [hthree, List.length_map] at hle
    omega

#print axioms counts_after_pluck
#print axioms pluck_consumes_tip
#print axioms newVariable_visible

end WidthPaper.ReadTwo

