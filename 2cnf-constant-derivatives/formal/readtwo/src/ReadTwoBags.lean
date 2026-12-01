import ReadTwoGenerated

namespace WidthPaper.ReadTwo

def updateBag {n : Nat} (b : Finset (Fin n)) : RawEvent n → Finset (Fin n)
  | .introduce v _ => insert v b
  | .clause _ => b
  | .forget v _ => b.erase v

/-- Compact explicit bags; this computation does not examine the declaration count. -/
def eventBags {n : Nat} (b : Finset (Fin n)) : List (RawEvent n) → List (Finset (Fin n))
  | [] => [b]
  | e :: es => b :: eventBags (updateBag b e) es

def Context.live {n : Nat} (s : Context n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (s.loc v).isSome)

@[simp] theorem mem_live {n : Nat} {s : Context n} {v : Fin n} :
    v ∈ s.live ↔ (s.loc v).isSome := by simp [Context.live]

@[simp] theorem empty_live (n : Nat) : (Context.empty n).live = ∅ := by
  ext v
  simp [Context.empty]

theorem live_advance {n : Nat} (s : Context n) (e : RawEvent n) :
    (s.advance e).live = updateBag s.live e := by
  ext v
  cases e with
  | introduce u j =>
    by_cases h : v = u
    · subst v
      simp [Context.advance,RawEvent.update,updateBag]
    · simp [Context.advance,RawEvent.update,updateBag,h]
  | clause => rfl
  | forget u j =>
    by_cases h : v = u
    · subst v
      simp [Context.advance,RawEvent.update,updateBag]
    · simp [Context.advance,RawEvent.update,updateBag,h]

theorem live_card {n : Nat} {s : Context n} (h : s.Invariant) : s.live.card ≤ 3 := by
  let map (v : s.live) : Fin 3 := (s.loc v).get (mem_live.mp v.property)
  have hinj : Function.Injective map := by
    intro a b he
    apply Subtype.ext
    have holds (v : s.live) : s.loc v.val = some (map v) :=
      (Option.some_get (mem_live.mp v.property)).symm
    exact h.1 (holds a) ((holds b).trans (congrArg some he.symm))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective map hinj

theorem ValidTrace.bags_bounded {n : Nat} {s t : Context n} {es}
    (tr : ValidTrace s es t) (hs : s.Invariant) :
    ∀ b ∈ eventBags s.live es, b.card ≤ 3 := by
  induction tr with
  | nil s =>
    intro b hb
    simp only [eventBags,List.mem_singleton] at hb
    exact hb ▸ live_card hs
  | @cons s e es t he tail ih =>
    intro b hb
    simp only [eventBags,List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact live_card hs
    · rw [← live_advance] at hb
      exact ih (advance_invariant hs he) b hb

theorem ValidTrace.clause_host {n : Nat} {s t : Context n} {es}
    (tr : ValidTrace s es t) {c : Clause n} (hc : c ∈ t.clauses) :
    c ∈ s.clauses ∨ ∃ b ∈ eventBags s.live es, ∀ l ∈ c, l.index ∈ b := by
  induction tr with
  | nil => exact Or.inl hc
  | @cons s e es t he tail ih =>
    rcases ih hc with hp | ⟨b,hb,h⟩
    · cases e with
      | introduce => exact Or.inl hp
      | forget => exact Or.inl hp
      | clause d =>
        change c ∈ d :: s.clauses at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inr ⟨s.live, by simp [eventBags], fun l hl => mem_live.mpr (he l hl)⟩
        · exact Or.inl hp
    · exact Or.inr ⟨b,List.mem_cons_of_mem _ (live_advance s e ▸ hb),h⟩

def rawBags (x : Raw2CNF) : List (Finset (Fin x.n)) :=
  eventBags ∅ (rawEvents x)

theorem rawBags_width_two {x : Raw2CNF} (h : x.ReadTwo) :
    ∀ b ∈ rawBags x, b.card ≤ 3 := by
  obtain ⟨s,tr,_,_,_⟩ := rawEvents_verified h
  simpa only [rawBags,empty_live] using tr.bags_bounded (empty_invariant x.n)

theorem rawBags_host {x : Raw2CNF} (h : x.ReadTwo) (c : Clause x.n) (hc : c ∈ x.clauses) :
    ∃ b ∈ rawBags x, ∀ l ∈ c, l.index ∈ b := by
  obtain ⟨s,tr,_,hp,_⟩ := rawEvents_verified h
  have eq := tr.clause_host (hp.mem_iff.mpr hc)
  rcases eq with impossible | ⟨b,hb,he⟩
  · exact False.elim (List.not_mem_nil impossible)
  · rw [empty_live] at hb
    exact ⟨b,hb,he⟩

theorem disappeared_closed {n : Nat} (s : Context n) (e : RawEvent n) (v : Fin n)
    (h : v ∈ s.live) (hn : v ∉ (s.advance e).live) : v ∈ (s.advance e).closed := by
  rw [live_advance] at hn
  cases e with
  | introduce w j => exact False.elim (hn (Finset.mem_insert_of_mem h))
  | clause c => exact False.elim (hn h)
  | forget w j =>
    by_cases hv : v = w
    · subst w
      exact Finset.mem_insert_self _ _
    · exact False.elim (hn (Finset.mem_erase.mpr ⟨hv,h⟩))

theorem ValidTrace.retired_absent {n : Nat} {s t : Context n} {es}
    (tr : ValidTrace s es t) (inv : s.Invariant) (v : Fin n) (hv : v ∈ s.closed) :
    ∀ b ∈ eventBags s.live es, v ∉ b := by
  have absent : ∀ (u : Context n), u.Invariant → v ∈ u.closed → v ∉ u.live := by
    intro u hi hu
    simp [hi.2 v hu]
  induction tr with
  | nil s =>
    intro b hb
    simp only [eventBags,List.mem_singleton] at hb
    exact hb ▸ absent s inv hv
  | @cons s e es t he tail ih =>
    have h' : v ∈ (s.advance e).closed := by
      cases e with
      | introduce => exact hv
      | clause => exact hv
      | forget => exact Finset.mem_insert_of_mem hv
    intro b hb
    simp only [eventBags,List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact absent s inv hv
    · rw [← live_advance] at hb
      exact ih (advance_invariant inv he) h' b hb

theorem ValidTrace.live_suffix {n : Nat} {s t : Context n} {es}
    (tr : ValidTrace s es t) (inv : s.Invariant) (v : Fin n) (hv : v ∈ s.live) :
    ∃ middle suffix, eventBags s.live es = middle ++ suffix ∧
      (∀ b ∈ middle, v ∈ b) ∧ (∀ b ∈ suffix, v ∉ b) := by
  induction tr with
  | nil s => exact ⟨[s.live],[],rfl,(fun _ h => (List.mem_singleton.mp h).symm ▸ hv),by simp⟩
  | @cons s e es t he tail ih =>
    have hi := advance_invariant inv he
    by_cases hv' : v ∈ (s.advance e).live
    · obtain ⟨middle,suffix,hb,hm,hs⟩ := ih hi hv'
      refine ⟨s.live :: middle,suffix,?_,?_,hs⟩
      · simp only [eventBags,← live_advance,hb,List.cons_append]
      · intro b h
        rcases List.mem_cons.mp h with rfl | h
        · exact hv
        · exact hm b h
    · have hr := tail.retired_absent hi v (disappeared_closed s e v hv hv')
      exact ⟨[s.live],eventBags (s.advance e).live es,by simp [eventBags,live_advance],
        (fun _ h => (List.mem_singleton.mp h).symm ▸ hv),hr⟩

/-- Every variable has a single interval of live bags, including an empty
interval for an unused declared variable. -/
theorem ValidTrace.single_interval {n : Nat} {s t : Context n} {es}
    (tr : ValidTrace s es t) (inv : s.Invariant) (v : Fin n) :
    ∃ prior middle suffix, eventBags s.live es = prior ++ middle ++ suffix ∧
      (∀ b ∈ prior, v ∉ b) ∧ (∀ b ∈ middle, v ∈ b) ∧ (∀ b ∈ suffix, v ∉ b) := by
  induction tr with
  | nil s =>
    by_cases h : v ∈ s.live
    · exact ⟨[],[s.live],[],rfl,by simp,(fun _ he => (List.mem_singleton.mp he).symm ▸ h),by simp⟩
    · exact ⟨[s.live],[],[],rfl,(fun _ he => (List.mem_singleton.mp he).symm ▸ h),by simp,by simp⟩
  | @cons s e es t he tail ih =>
    by_cases h : v ∈ s.live
    · have tr' : ValidTrace s (e :: es) t := .cons he tail
      obtain ⟨middle,suffix,hm,hm',hs⟩ := tr'.live_suffix inv v h
      exact ⟨[],middle,suffix,by simpa,by simp,hm',hs⟩
    · obtain ⟨prior,middle,suffix,hb,hp,hm,hs⟩ := ih (advance_invariant inv he)
      refine ⟨s.live :: prior,middle,suffix,?_,?_,hm,hs⟩
      · simp only [eventBags,← live_advance,hb,List.cons_append]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact h
        · exact hp b hb

theorem rawBags_intervals {x : Raw2CNF} (h : x.ReadTwo) (v : Fin x.n) :
    ∃ prior middle suffix, rawBags x = prior ++ middle ++ suffix ∧
      (∀ b ∈ prior, v ∉ b) ∧ (∀ b ∈ middle, v ∈ b) ∧ (∀ b ∈ suffix, v ∉ b) := by
  obtain ⟨s,tr,_,_,_⟩ := rawEvents_verified h
  simpa only [rawBags,empty_live] using tr.single_interval (empty_invariant x.n) v

#print axioms rawBags_intervals

#print axioms rawBags_width_two
#print axioms rawBags_host

end WidthPaper.ReadTwo

