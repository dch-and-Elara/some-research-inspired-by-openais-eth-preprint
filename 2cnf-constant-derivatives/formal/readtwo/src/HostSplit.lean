import ScanPending

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false

def cutAt {α : Type} (xs : List α) (idx : Option Nat) : Option (α × List α) :=
  idx.bind fun i => match xs.drop i with
    | [] => none
    | a::rest => some (a,xs.take i++rest)

/-- The physical search returns this split position. At a hit, splitting
the original record list there and dropping its head realizes exactly
the stable pluck in the scheduler's state transition. -/
theorem pluck_split {α : Type} (p : α → Bool) (xs : List α) :
    pluck p xs = cutAt xs (xs.findIdx? p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x = true
    · simp [pluck,List.findIdx?_cons,h,cutAt]
    · simp only [pluck,List.findIdx?_cons,Bool.eq_false_of_not_eq_true h]
      rw [ih]
      cases hidx : xs.findIdx? p with
      | none => rfl
      | some i =>
        cases hx : xs.drop i <;>
          simp [cutAt,Option.map_some,Option.bind_some,List.take_succ_cons,List.drop_succ_cons,hx]

theorem first_host_refines_pluck (key : Word) (cs : List NumClause) :
    pluck (containsId key) cs = cutAt cs ((cs.map slots).findIdx? (Scan.rowMatches key)) ∨
      ∃ c ∈ cs, 2 < c.length := by
  by_cases h : ∀ c ∈ cs, c.length ≤ 2
  · left
    rw [findIdx_slots key cs h]
    exact pluck_split (containsId key) cs
  · right
    push_neg at h
    exact h

#print axioms pluck_split
#print axioms first_host_refines_pluck
end WidthPaper.ReadTwo.Complete
