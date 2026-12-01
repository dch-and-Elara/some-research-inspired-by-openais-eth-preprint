import LaneMeaning

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedClause)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000

theorem bytes_append (a b : List Event) : bytes (a++b) = bytes a ++ bytes b := by
  simp [bytes,eventWord]

private theorem picked_empty {q : NumCursor} {c : NumClause} (keys : ∀ l ∈ c, l.2 ≠ []) :
    ((findNew q c).getD []).isEmpty = (findNew q c).isNone := by
  cases f : findNew q c with
  | none => rfl
  | some u =>
    obtain ⟨l,h,e⟩ := List.mem_map.mp (fresh_absent f).2
    subst u
    simpa using keys l h

private theorem fresh_side (base : Bank Word) (q : NumCursor) (cs : List NumClause) (acc : Word)
    (c : NumClause) (ok : validTip q) : newSide (loaded base q cs acc c) = bornSide q := by
  unfold newSide
  rw [side_loaded _ _ _ _ _ _ ok]
  cases bornSide q <;> rfl

theorem stored_chunk (base : Bank Word) (q : NumCursor) (cs : List NumClause) (acc : Word)
    (c : NumClause) (ar : c.length ≤ 2) (keys : ∀ l ∈ c, l.2 ≠ [])
    (meet : c = [] ∨ ∃ k ∈ c, (q.loc k.2).isSome = true) (ok : validTip q) :
    storedEvents (loaded base q cs acc c) = localChunk q c := by
  unfold storedEvents newEvent
  rw [picked_semantic _ _ _ _ _ ar keys,picked_empty keys,fresh_side _ _ _ _ _ ok,
    table_semantic _ _ _ _ _ ar keys meet ok]
  unfold localChunk
  congr 1
  · cases findNew q c <;> rfl
  · cases q with
    | idle | anchor => rfl
    | tip a v b =>
      change (if v.isEmpty then [] else [Event.forget (sideSlot ((some b : Option Bool) == some true))]) = _
      change v ≠ [] at ok
      cases v with | nil => contradiction | cons => cases b <;> rfl

theorem hosted_state (base : Bank Word) (q : NumCursor) (cs : List NumClause) (acc : Word)
    (c : NumClause) (ar : c.length ≤ 2) (keys : ∀ l ∈ c, l.2 ≠ [])
    (meet : c = [] ∨ ∃ k ∈ c, (q.loc k.2).isSome = true) (ok : validTip q)
    (idle : q = .idle → c = []) :
    clauseTail.eval (loaded base q cs acc c) = sweepBank base (hostedNext q c) cs []
      ((bytes (localChunk q c)).reverse++acc) := by
  rw [tail_effect _ rfl,stored_chunk _ _ _ _ _ ar keys meet ok,picked_semantic _ _ _ _ _ ar keys,
    picked_empty keys,fresh_side _ _ _ _ _ ok]
  have fields : anchorWord (hostedNext q c) = anchorWord q ∧
      tipWord (hostedNext q c) = (findNew q c).getD [] ∧
      sideWord (hostedNext q c) = (if (findNew q c).isNone then [] else [bornSide q]) := by
    cases q with
    | idle => rw [idle rfl]; decide
    | anchor a => cases h : findNew (.anchor a) c <;> simp [hostedNext,h,anchorWord,tipWord,sideWord]
    | tip a v b => cases h : findNew (.tip a v b) c <;> simp [hostedNext,h,anchorWord,tipWord,sideWord]
  obtain ⟨ha,hv,hs⟩ := fields
  simp only [sweepBank,ha,hv,hs]
  rfl

/-- The actual selected-clause block, including its clock and full bank frame. -/
theorem consume_host (base : Bank Word) (q : NumCursor) (cs : List NumClause) (acc : Word)
    (c : NumClause) (m : Nat) (bd : Bounded (sweepBank base q cs (signedClause c) acc) m)
    (ar : c.length ≤ 2) (keys : ∀ l ∈ c, l.2 ≠ []) (active : q ≠ .idle → anchorWord q ≠ [])
    (meet : c = [] ∨ ∃ k ∈ c, ((startHost q c).loc k.2).isSome = true) (ok : validTip (startHost q c)) :
    ∃ t ≤ clauseFactor*(m+1), Exec processClause (sweepBank base q cs (signedClause c) acc) t
      (sweepBank base (hostedNext (startHost q c) c) cs []
        ((bytes (localChunk (startHost q c) c)).reverse++startBytes q c acc)) := by
  obtain ⟨t,lim,run⟩ := process_clause _ m c bd ar rfl rfl rfl rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have idle : startHost q c = .idle → c = [] := by cases q <;> cases c <;> simp [startHost]
  rw [evalClause,class_shape _ _ _ _ _ active,hosted_state _ _ _ _ _ ar keys meet ok idle] at run
  exact ⟨t,lim,run⟩

#print axioms stored_chunk
#print axioms consume_host
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
