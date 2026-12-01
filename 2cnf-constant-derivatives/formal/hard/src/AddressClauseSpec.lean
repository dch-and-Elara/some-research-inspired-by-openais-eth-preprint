import AddressSlotOrder
import Mathlib.Data.List.Sort

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

def rankedLT (l r : RankedLiteral) : Bool := decide (rankedValue l < rankedValue r)

def insertStrict {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | a::as => if lt a x then a::insertStrict lt x as
      else if lt x a then x::a::as else a::as

def strictSort {α : Type} (lt : α → α → Bool) (xs : List α) : List α :=
  xs.foldl (fun acc x => insertStrict lt x acc) []

def canonicalLits (c : List RankedLiteral) : List RankedLiteral := strictSort rankedLT c

def liveIndices (n : Nat) : List (Fin 3) := ([0,1,2] : List (Fin 3)).take n

def selectedIndices (n : Nat) (w : WidthPaper.Word) : List (Fin 3) :=
  strictSort (flagLT w) (liveIndices n)

def getRanked (c : List RankedLiteral) (i : Fin 3) : RankedLiteral :=
  (slotLiteral c i).getD (false,0)

theorem liveIndices_present (c : List RankedLiteral) (cap : c.length ≤ 3)
    (i : Fin 3) (h : i ∈ liveIndices c.length) :
    slotLiteral c i = some (getRanked c i) := by
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,_ | ⟨e,rest⟩⟩⟩⟩
  all_goals try simp at cap
  all_goals fin_cases i <;> first | rfl | simp [liveIndices] at h

theorem liveIndices_map (c : List RankedLiteral) (cap : c.length ≤ 3) :
    (liveIndices c.length).map (getRanked c) = c := by
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,_ | ⟨e,rest⟩⟩⟩⟩
  all_goals first | rfl | simp at cap

theorem mem_insertStrict {α : Type} (lt : α → α → Bool) (x : α) (xs : List α) (v : α)
    (h : v ∈ insertStrict lt x xs) : v = x ∨ v ∈ xs := by
  induction xs with
  | nil => simpa [insertStrict] using h
  | cons a as ih =>
    by_cases e : lt a x = true
    · simp only [insertStrict,if_pos e,List.mem_cons] at h
      rcases h with h | h
      · exact Or.inr (List.mem_cons.mpr (Or.inl h))
      · rcases ih h with rfl | rest
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ rest)
    · by_cases d : lt x a = true <;> simp [insertStrict,e,d] at h ⊢
      · exact h
      · exact Or.inr h

private theorem map_insert {α β : Type} (lt : α → α → Bool) (rt : β → β → Bool)
    (f : α → β) (p : α → Prop) (eq : ∀ x y, p x → p y → lt x y = rt (f x) (f y))
    (x : α) (xs : List α) (hx : p x) (hs : ∀ y ∈ xs, p y) :
    (insertStrict lt x xs).map f = insertStrict rt (f x) (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have h := hs a List.mem_cons_self
    have tailEq := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    simp only [insertStrict,List.map_cons,eq a x h hx,eq x a hx h]
    cases rt (f a) (f x)
    · cases rt (f x) (f a) <;> rfl
    · simp only [if_true,List.map_cons,tailEq]

private theorem map_fold {α β : Type} (lt : α → α → Bool) (rt : β → β → Bool)
    (f : α → β) (p : α → Prop) (eq : ∀ x y, p x → p y → lt x y = rt (f x) (f y))
    (rows acc : List α) (hr : ∀ i ∈ rows, p i) (ha : ∀ i ∈ acc, p i) :
    (rows.foldl (fun s i => insertStrict lt i s) acc).map f =
      (rows.map f).foldl (fun s i => insertStrict rt i s) (acc.map f) := by
  induction rows generalizing acc with
  | nil => rfl
  | cons i rest ih =>
    have hi := hr i List.mem_cons_self
    have accp (j : α) (h : j ∈ insertStrict lt i acc) : p j := by
      rcases mem_insertStrict lt i acc j h with rfl | e
      · exact hi
      · exact ha _ e
    simp only [List.foldl_cons,List.map_cons]
    rw [ih _ (fun y hy => hr y (List.mem_cons_of_mem _ hy)) accp,map_insert lt rt f p eq i acc hi ha]

private theorem fold_subset {α : Type} (lt : α → α → Bool) (xs acc : List α) (i : α) :
    i ∈ xs.foldl (fun s x => insertStrict lt x s) acc → i ∈ xs ∨ i ∈ acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons a as ih =>
    intro h
    rcases ih _ h with tail | post
    · exact Or.inl (List.mem_cons_of_mem _ tail)
    · rcases mem_insertStrict lt a acc i post with rfl | ini
      · exact Or.inl List.mem_cons_self
      · exact Or.inr ini

theorem selectedIndices_present (c : List RankedLiteral) (cap : c.length ≤ 3)
    (i : Fin 3) (h : i ∈ selectedIndices c.length (comparisonFlags c)) :
    slotLiteral c i = some (getRanked c i) := by
  have b := fold_subset (flagLT (comparisonFlags c)) (liveIndices c.length) [] i h
  exact liveIndices_present c cap i (by simpa using b)

theorem selectedIndices_exact (c : List RankedLiteral) (cap : c.length ≤ 3) :
    (selectedIndices c.length (comparisonFlags c)).filterMap (slotLiteral c) = canonicalLits c := by
  let slots := liveIndices c.length
  let sel := selectedIndices c.length (comparisonFlags c)
  have cmp (i j : Fin 3) (hi : i ∈ slots) (hj : j ∈ slots) :
      flagLT (comparisonFlags c) i j = rankedLT (getRanked c i) (getRanked c j) := by
    rw [flagLT_exact]
    simp only [compareOutcome,liveIndices_present c cap i hi,liveIndices_present c cap j hj,rankedLT]
  have map := map_fold (flagLT (comparisonFlags c)) rankedLT (getRanked c)
    (fun i => i ∈ slots) cmp slots [] (fun _ h => h) (by simp)
  change sel.map (getRanked c) = ((liveIndices c.length).map (getRanked c)).foldl
    (fun acc x => insertStrict rankedLT x acc) [] at map
  rw [liveIndices_map c cap] at map
  have joined : sel.filterMap (slotLiteral c) = sel.map (getRanked c) := by
    have h := fun i hi => selectedIndices_present c cap i hi
    have aux (parts : List (Fin 3)) (ok : ∀ i ∈ parts, slotLiteral c i = some (getRanked c i)) :
        parts.filterMap (slotLiteral c) = parts.map (getRanked c) := by
      induction parts with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.filterMap_cons,List.map_cons,ok b List.mem_cons_self,
          ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))]
    exact aux sel h
  exact joined.trans map

theorem insertStrict_length {α : Type} (lt : α → α → Bool) (x : α) (xs : List α) :
    (insertStrict lt x xs).length ≤ xs.length+1 := by
  induction xs with
  | nil => exact le_rfl
  | cons a as ih =>
    simp only [insertStrict,List.length_cons]
    split
    · simp only [List.length_cons]
      omega
    · split <;> simp only [List.length_cons] <;> omega

theorem strictSort_length {α : Type} (lt : α → α → Bool) (xs : List α) :
    (strictSort lt xs).length ≤ xs.length := by
  have h (ys acc : List α) :
      (ys.foldl (fun s x => insertStrict lt x s) acc).length ≤ ys.length+acc.length := by
    induction ys generalizing acc with
    | nil => simp
    | cons a as ih =>
      have sizes := insertStrict_length lt a acc
      have tail := ih (insertStrict lt a acc)
      simp only [List.foldl_cons,List.length_cons]
      omega
  simpa only [strictSort,List.length_nil,Nat.add_zero] using h xs [] 

theorem selectedIndices_length (n : Nat) (flags : WidthPaper.Word) :
    (selectedIndices n flags).length ≤ n :=
  (strictSort_length _ _).trans (by simp [liveIndices])


#print axioms selectedIndices_exact

end WidthPaper.ReductionComplete.Normalize

