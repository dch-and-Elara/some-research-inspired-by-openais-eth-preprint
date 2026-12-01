import BinarySAT
import Mathlib.Data.Finset.Card

namespace WidthPaper

def SAT3.used (s : SAT3) : Finset (Fin s.n) :=
  (s.clauses.flatMap (List.map Literal.index)).toFinset

theorem SAT3.mem_used (s : SAT3) {c : List (Literal s.n)} (hc : c ∈ s.clauses)
    {l : Literal s.n} (hl : l ∈ c) : l.index ∈ s.used :=
  List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩)

theorem SAT3.used_bound (s : SAT3) : s.used.card ≤ 3*s.clauses.length := by
  have lengths : ∀ cs : List (List (Literal s.n)),
      (∀ c ∈ cs, c.length ≤ 3) → (cs.flatMap (List.map Literal.index)).length ≤ 3*cs.length := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro h
      have hc := h c (by simp)
      have hs := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
      omega
  exact (List.toFinset_card_le (l := s.clauses.flatMap (List.map Literal.index))).trans
    (lengths s.clauses s.sizeClause)

noncomputable def SAT3.denseNumber (s : SAT3) :
    {v // v ∈ s.used} ≃ Fin s.used.card :=
  (Fintype.equivFin _).trans (finCongr (Fintype.card_coe s.used))

noncomputable def SAT3.denseLiteral (s : SAT3) (c : {c // c ∈ s.clauses}) (l : {l // l ∈ c.val}) :
    Literal s.used.card :=
  ⟨s.denseNumber ⟨l.1.index,s.mem_used c.2 l.2⟩, l.1.sign⟩

noncomputable def SAT3.denseClause (s : SAT3) (c : {c // c ∈ s.clauses}) :
    List (Literal s.used.card) :=
  c.val.attach.map (s.denseLiteral c)

noncomputable def SAT3.dense (s : SAT3) : SAT3 := by
  refine ⟨s.used.card,s.clauses.attach.map s.denseClause,?_⟩
  intro c hc
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp hc
  simpa [denseClause] using s.sizeClause raw.1 raw.2

theorem SAT3.dense_yes (s : SAT3) : s.dense.yes ↔ s.yes := by
  classical
  constructor
  · rintro ⟨a,h⟩
    let mapped : Fin s.n → Bool := fun i => if hi : i ∈ s.used then a (s.denseNumber ⟨i,hi⟩) else false
    refine ⟨mapped,fun c hc => ?_⟩
    let raw : {c // c ∈ s.clauses} := ⟨c,hc⟩
    have hmem : s.denseClause raw ∈ s.dense.clauses :=
      List.mem_map.mpr ⟨raw,List.mem_attach _ _,rfl⟩
    obtain ⟨l,hl,he⟩ := h _ hmem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    exact ⟨j.1,j.2,by simpa [mapped,denseLiteral,Literal.eval,s.mem_used hc j.2] using he⟩
  · rintro ⟨a,h⟩
    refine ⟨fun i => a (s.denseNumber.symm i).val,fun c hc => ?_⟩
    obtain ⟨raw,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,hv⟩ := h raw.1 raw.2
    refine ⟨s.denseLiteral raw ⟨l,hl⟩,List.mem_map.mpr ⟨_,List.mem_attach _ _,rfl⟩,?_⟩
    simpa [denseLiteral,Literal.eval] using hv

theorem SAT3.dense_word_iff (s : SAT3) : SAT3Language s.dense.word ↔ SAT3Language s.word :=
  (sat3_language_encoded _).trans (s.dense_yes.trans (sat3_language_encoded _).symm)

end WidthPaper
