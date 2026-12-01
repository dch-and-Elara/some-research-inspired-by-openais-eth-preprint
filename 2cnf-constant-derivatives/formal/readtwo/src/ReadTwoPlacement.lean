import ReadTwoIncidence
import ReadTwoGlobal

namespace WidthPaper.ReadTwo

/-- Pending clauses may not use a retired variable. Every previously hosted
literal is either still live or already retired. -/
structure WellPlaced {n : Nat} (s : Context n) (cs : List (Clause n)) : Prop where
  processed : ∀ c ∈ s.clauses, ∀ l ∈ c, (s.loc l.index).isSome ∨ l.index ∈ s.closed
  pending : ∀ v ∈ incidences cs, v ∉ s.closed

theorem placed_initial (x : Raw2CNF) : WellPlaced (Context.empty x.n) x.clauses := by
  constructor <;> simp [Context.empty]

theorem member_incidence {n : Nat} {cs : List (Clause n)} {c : Clause n} {l : Literal n}
    (hc : c ∈ cs) (hl : l ∈ c) : l.index ∈ incidences cs :=
  mem_incidences.mpr ⟨c,hc,containsVar_spec.mpr ⟨l,hl,rfl⟩⟩

theorem WellPlaced.introLegal {n : Nat} {s : Context n} {cs : List (Clause n)}
    (h : WellPlaced s cs) {v : Fin n} {j : Fin 3}
    (hv : s.loc v = none) (hj : Vacant s.loc j) (hu : v ∈ incidences cs) :
    s.Legal (.introduce v j) := by
  refine ⟨hv,hj,h.pending v hu,?_⟩
  intro c hc l hl he
  rcases h.processed c hc l hl with live | past
  · simp [he,hv] at live
  · exact h.pending v hu (he ▸ past)

theorem WellPlaced.afterIntro {n : Nat} {s : Context n} {cs : List (Clause n)}
    (h : WellPlaced s cs) (v : Fin n) (j : Fin 3) :
    WellPlaced (s.advance (.introduce v j)) cs := by
  refine ⟨?_,h.pending⟩
  intro c hc l hl
  change (Function.update s.loc v (some j) l.index).isSome ∨ l.index ∈ s.closed
  by_cases e : l.index = v
  · rw [e, Function.update_self]
    exact Or.inl rfl
  · rw [Function.update_of_ne e]
    exact h.processed c hc l hl

theorem WellPlaced.afterHost {n : Nat} {s : Context n} {cs rest : List (Clause n)}
    (h : WellPlaced s cs) (c : Clause n) (hc : visible s.loc c) (hp : cs.Perm (c :: rest)) :
    WellPlaced (s.advance (.clause c)) rest := by
  constructor
  · intro d hd l hl
    change d ∈ c :: s.clauses at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Or.inl (hc l hl)
    · exact h.processed d hd l hl
  · intro v hv
    obtain ⟨d,hd,e⟩ := mem_incidences.mp hv
    exact h.pending v (mem_incidences.mpr ⟨d,hp.mem_iff.mpr (List.mem_cons_of_mem _ hd),e⟩)

theorem WellPlaced.afterForget {n : Nat} {s : Context n} {cs : List (Clause n)}
    (h : WellPlaced s cs) (v : Fin n) (j : Fin 3) (hz : v ∉ incidences cs) :
    WellPlaced (s.advance (.forget v j)) cs := by
  constructor
  · intro c hc l hl
    change (Function.update s.loc v none l.index).isSome ∨ l.index ∈ insert v s.closed
    by_cases e : l.index = v
    · simp [e]
    · rw [Function.update_of_ne e]
      exact (h.processed c hc l hl).imp_right (fun hb => Finset.mem_insert_of_mem hb)
  · intro u hu
    change u ∉ insert v s.closed
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun e => hz (e ▸ hu),h.pending u hu⟩

theorem placed_forget_legal {n : Nat} {s : Context n}
    {v : Fin n} {j : Fin 3}
    (hv : s.loc v = some j) (hd : Detached s.loc s.closed) :
    s.Legal (.forget v j) :=
  ⟨hv,fun he => Option.noConfusion (hv.symm.trans (hd v he))⟩

theorem ValidTrace.append {n : Nat} {s t u : Context n} {xs ys : List (RawEvent n)}
    (hx : ValidTrace s xs t) (hy : ValidTrace t ys u) : ValidTrace s (xs ++ ys) u := by
  induction hx with
  | nil => exact hy
  | cons he ht ih => exact .cons he (ih hy)

theorem Cursor.anchor_live {n : Nat} (a : Fin n) :
    (Cursor.anchor a).loc a = some 0 := by simp [Cursor.loc]

theorem Cursor.tip_live {n : Nat} {a v : Fin n} (hne : v ≠ a) (b : Bool) :
    (Cursor.tip a v b).loc v = some (sideSlot b) := by simp [Cursor.loc, hne]

theorem Cursor.anchor_vacant {n : Nat} (a : Fin n) (b : Bool) :
    Vacant (Cursor.anchor a).loc (sideSlot b) := by
  intro u
  by_cases e : u = a <;> cases b <;> simp [Cursor.loc, e, sideSlot]

theorem Cursor.tip_vacant {n : Nat} (a v : Fin n) (b : Bool) :
    Vacant (Cursor.tip a v b).loc (sideSlot (!b)) := by
  intro u
  change (if u = a then some 0 else if u = v then some (sideSlot b) else none) ≠ _
  split
  · cases b <;> simp [sideSlot]
  · split <;> cases b <;> simp [sideSlot]

theorem Cursor.push_anchor {n : Nat} (a : Fin n) :
    Function.update (Cursor.idle : Cursor n).loc a (some 0) = (Cursor.anchor a).loc := by
  funext u
  by_cases e : u = a
  · subst u
    simp [Cursor.loc]
  · simp [Cursor.loc, e]

theorem Cursor.pop_anchor {n : Nat} (a : Fin n) :
    Function.update (Cursor.anchor a).loc a none = (Cursor.idle : Cursor n).loc := by
  funext u
  by_cases e : u = a
  · subst u
    simp [Cursor.loc]
  · simp [Cursor.loc, e]

theorem Cursor.push_tip {n : Nat} {a v : Fin n} (hne : v ≠ a) (b : Bool) :
    Function.update (Cursor.anchor a).loc v (some (sideSlot b)) = (Cursor.tip a v b).loc := by
  funext u
  by_cases e : u = v
  · subst u
    simp [Cursor.loc, hne]
  · simp [Cursor.loc, e]

theorem Cursor.pop_tip {n : Nat} {a v : Fin n} (hne : v ≠ a) (b : Bool) :
    Function.update (Cursor.tip a v b).loc v none = (Cursor.anchor a).loc := by
  funext u
  by_cases e : u = v
  · subst u
    simp [Cursor.loc, hne]
  · simp [Cursor.loc, e]

theorem Cursor.replace_tip {n : Nat} {a v u : Fin n} (ha : v ≠ a)
    (hu : u ≠ a) (hv : u ≠ v) (b : Bool) :
    Function.update (Function.update (Cursor.tip a v b).loc u (some (sideSlot (!b)))) v none =
      (Cursor.tip a u (!b)).loc := by
  funext x
  by_cases e : x = v
  · subst x
    simp [Cursor.loc,ha,Ne.symm hv]
  · by_cases e' : x = u
    · subst x
      simp [Function.update_of_ne e,Cursor.loc,hu]
    · simp [Cursor.loc, e, e']

#print axioms WellPlaced.introLegal
#print axioms WellPlaced.afterHost
#print axioms WellPlaced.afterForget

end WidthPaper.ReadTwo

