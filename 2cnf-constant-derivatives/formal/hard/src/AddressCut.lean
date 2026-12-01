import PublicCut

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

def sharedOne (n k : Nat) : Finset (AddrVars (Fin n) (Fin k)) :=
  univ.image Sum.inr

def sharedZero (n k : Nat) : Finset (ZeroVars (Fin n) (Fin k)) :=
  ((sharedOne n k).image Sum.inl) ∪ {Sum.inr ()}

theorem sharedOne_card (n k : Nat) : (sharedOne n k).card ≤ k := by
  unfold sharedOne
  simpa only [card_univ,Fintype.card_fin] using
    (card_image_le (f := @Sum.inr (Fin n × Bool) (Fin k)) (s := univ))

theorem sharedZero_card (n k : Nat) : (sharedZero n k).card ≤ k+1 := by
  exact (card_union_le _ _).trans (by
    have ha := (card_image_le (f := @Sum.inl (AddrVars (Fin n) (Fin k)) Unit)
      (s := sharedOne n k)).trans (sharedOne_card n k)
    simpa only [card_singleton] using Nat.add_le_add_right ha 1)

theorem sharedOne_address (y : Fin k) : (onePins n k).address y ∈ sharedOne n k :=
  mem_image.mpr ⟨_,mem_univ _,rfl⟩

theorem sharedZero_address (y : Fin k) : (zeroPins n k).address y ∈ sharedZero n k :=
  mem_union_left _ (mem_image.mpr ⟨_,sharedOne_address y,rfl⟩)

theorem sharedZero_tag : Sum.inr () ∈ sharedZero n k :=
  mem_union_right _ (mem_singleton_self _)

theorem phases_includes_shared {I : Type} (S : I → Prop) (p : Pins I n k) (xs : List (Fin n)) :
    ∀ A ∈ S :: xs.map (blockPins S p) ++ [S], ∀ v, S v → A v := by
  intro A hA v hv
  simp only [List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at hA
  rcases hA with (rfl | ⟨i,_,rfl⟩) | rfl
  · exact hv
  · exact Or.inl hv
  · exact hv

theorem phases_intersection {I : Type} (S : I → Prop) (p : Pins I n k) (xs : List (Fin n))
    (hn : xs.Nodup) (hi : ∀ i j b c, p.selector i b = p.selector j c → i = j) :
    (S :: xs.map (blockPins S p) ++ [S]).Pairwise (fun A B => ∀ v, A v → B v → S v) := by
  apply List.pairwise_cons.mpr
  refine ⟨fun _ _ _ hv _ => hv,?_⟩
  apply List.pairwise_append.mpr
  refine ⟨?_,List.pairwise_singleton _ _,?_⟩
  · apply List.pairwise_map.mpr
    apply hn.imp
    intro i j hij v ha hb
    rcases ha with h | ⟨b,hb'⟩
    · exact h
    rcases hb with h | ⟨c,hc'⟩
    · exact h
    exact False.elim (hij (hi i j b c (hb'.trans hc'.symm)))
  · intro A hA B hB v ha hb
    have he : B = S := List.mem_singleton.mp hB
    subst B
    exact hb

theorem phases_finite {I : Type} [DecidableEq I] (S : Finset I) (p : Pins I n k)
    (xs : List (Fin n)) {A : I → Prop}
    (hA : A ∈ (fun v => v ∈ S) :: xs.map (blockPins (fun v => v ∈ S) p) ++ [fun v => v ∈ S]) :
    ∃ D : Finset I, D.card ≤ S.card+2 ∧ ∀ v, A v → v ∈ D := by
  simp only [List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at hA
  rcases hA with (rfl | ⟨i,_,rfl⟩) | rfl
  · exact ⟨S,by omega,fun _ h => h⟩
  · refine ⟨insert (p.selector i false) (insert (p.selector i true) S),?_,?_⟩
    · have h₁ := card_insert_le (p.selector i true) S
      have h₂ := card_insert_le (p.selector i false) (insert (p.selector i true) S)
      omega
    · rintro v (h | ⟨b,hb⟩)
      · exact mem_insert_of_mem (mem_insert_of_mem h)
      · cases b <;> simp [← hb]
  · exact ⟨S,by omega,fun _ h => h⟩

theorem schedule_public_cut {I : Type} [DecidableEq I] {t : Table I}
    (S : Finset I) (p : Pins I n k)
    (hp : GatePhases ((fun v => v ∈ S) :: (List.finRange n).map (blockPins (fun v => v ∈ S) p) ++
      [fun v => v ∈ S]) t)
    (hi : ∀ i j b c, p.selector i b = p.selector j c → i = j)
    (j : Nat) (hj : j < t.length) :
    ∃ D : Finset I, D.card ≤ S.card+2 ∧ ∀ v, PublicSpan t j v → v ∈ D := by
  obtain ⟨A,hA,hcut⟩ := hp.cut _ (phases_includes_shared _ _ _)
    (phases_intersection _ _ _ (List.nodup_finRange _) hi) j hj
  obtain ⟨D,hD,hcap⟩ := phases_finite S p _ hA
  exact ⟨D,hD,fun v h => hcap v (hcut v h)⟩

/-- Condition on a private register at a cut, using only the raw gate
indices and the real output pin. It also covers the output of the current
gate before its first later use. -/
def PrivateSpan {I : Type} (t : Table I) (pin : Register I) (j v : Nat) : Prop :=
  v ≤ j ∧ (v = j ∨ v ∈ privateNeeded (t.drop j) (privateRefs pin))

theorem combined_cut {I : Type} [DecidableEq I] {run : Register I × Table I}
    {k : Nat} (hp : PrivateRun 8 0 [] run.2 (privateRefs run.1))
    (hpub : ∀ j < run.2.length, ∃ D : Finset I,
      D.card ≤ k ∧ ∀ v, PublicSpan run.2 j v → v ∈ D) (j : Nat) (hj : j < run.2.length) :
    ∃ D : Finset (Register I), D.card ≤ k+8 ∧ ∀ v,
      Sum.elim (PublicSpan run.2 j) (PrivateSpan run.2 run.1 j) v → v ∈ D := by
  obtain ⟨A,ha,hA⟩ := hpub j hj
  obtain ⟨B,hb,hB⟩ := hp.cut_certificate j hj
  refine ⟨A.disjSum B.toFinset, ?_, ?_⟩
  · rw [card_disjSum]
    have hl := List.toFinset_card_le B
    omega
  · intro v hv
    cases v with
    | inl x => simpa using hA x hv
    | inr x =>
      have hv' : PrivateSpan run.2 run.1 j x := hv
      have hx : x ∈ B := hB x (by simpa only [Nat.zero_add] using hv'.1)
        (by simpa only [Nat.zero_add] using hv'.2)
      simpa using hx

theorem one_address_cut (p : WidthPaper.SAT3) (h : 0 < (normalized p).length)
    (j : Nat) (hj : j < (emittedOne p h).2.length) :
    let run := emittedOne p h
    ∃ D : Finset (Register (AddrVars (Fin p.n) (Fin (addressWidth p)))),
      D.card ≤ addressWidth p+10 ∧ ∀ v,
      Sum.elim (PublicSpan run.2 j) (PrivateSpan run.2 run.1 j) v → v ∈ D := by
  let pins := onePins p.n (addressWidth p)
  obtain ⟨t,ht,hpriv⟩ := programOne_private_safe pins (rowClause p h) []
  obtain ⟨u,hu,hpub,_⟩ := programOne_phases pins sharedOne_address (rowClause p h) []
  simp only [List.nil_append] at ht hu
  have hp : PrivateRun 8 0 [] (emittedOne p h).2 (privateRefs (emittedOne p h).1) :=
    ht ▸ hpriv
  apply combined_cut (k := addressWidth p+2) hp _ j hj
  intro z hz
  obtain ⟨D,hd,hD⟩ := schedule_public_cut (sharedOne p.n (addressWidth p)) pins (hu ▸ hpub)
    (fun i i' b b' e => by exact congrArg Prod.fst (Sum.inl.inj e)) z hz
  exact ⟨D,hd.trans (Nat.add_le_add_right (sharedOne_card ..) 2),hD⟩

theorem zero_address_cut (p : WidthPaper.SAT3) (h : 0 < (normalized p).length)
    (j : Nat) (hj : j < (emittedZero p h).2.length) :
    let run := emittedZero p h
    ∃ D : Finset (Register (ZeroVars (Fin p.n) (Fin (addressWidth p)))),
      D.card ≤ addressWidth p+11 ∧ ∀ v,
      Sum.elim (PublicSpan run.2 j) (PrivateSpan run.2 run.1 j) v → v ∈ D := by
  let pins := zeroPins p.n (addressWidth p)
  obtain ⟨t,ht,hpriv⟩ := programZero_private_safe pins (.inr ()) (rowClause p h) []
  obtain ⟨u,hu,hpub,_⟩ := programZero_phases pins sharedZero_address _ sharedZero_tag (rowClause p h) []
  simp only [List.nil_append] at ht hu
  have hp : PrivateRun 8 0 [] (emittedZero p h).2 (privateRefs (emittedZero p h).1) :=
    ht ▸ hpriv
  apply combined_cut (k := addressWidth p+3) hp _ j hj
  intro z hz
  obtain ⟨D,hd,hD⟩ := schedule_public_cut (sharedZero p.n (addressWidth p)) pins (hu ▸ hpub)
    (fun i i' b b' e => by exact congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj e))) z hz
  exact ⟨D,hd.trans (Nat.add_le_add_right (sharedZero_card ..) 2),hD⟩

#print axioms one_address_cut
#print axioms zero_address_cut

end WidthPaper.FinalEmitter
