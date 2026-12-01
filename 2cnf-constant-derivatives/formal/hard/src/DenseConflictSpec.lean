import DenseNormalizeClause

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

/-- Test an unordered pair only once. A three-literal clause is
tautological if one of its three unordered pairs conflicts. -/
def pairConflict {n : Nat} (a b : Literal n) : Bool := b == CNFTrace.opposite a

def conflicts {n : Nat} : List (Literal n) → Word
  | a::b::c::_ => [pairConflict b c,pairConflict a c,pairConflict a b]
  | [a,b] => [pairConflict a b]
  | _ => []

private theorem oppositeEq {n : Nat} (a b : Literal n) :
    (CNFTrace.opposite a == b) = pairConflict a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [pairConflict,beq_iff_eq]
  exact eq_comm

private theorem opposite_flip {n : Nat} (a b : Literal n) :
    pairConflict a b = pairConflict b a := by
  have inv (l : Literal n) : CNFTrace.opposite (CNFTrace.opposite l) = l := by
    cases l with
    | mk i s => cases s <;> rfl
  apply Bool.eq_iff_iff.mpr
  simp only [pairConflict,beq_iff_eq]
  constructor <;> intro h
  · rw [h,inv]
  · rw [h,inv]

private theorem opposite_self {n : Nat} (l : Literal n) : pairConflict l l = false := by
  cases l with
  | mk i s =>
    cases s <;> apply beq_eq_false_iff_ne.mpr <;> intro h
    all_goals have he := congrArg Literal.sign h; contradiction

theorem conflicts_exact {n : Nat} (c : List (Literal n)) (cap : c.length ≤ 3) :
    (conflicts c).any id = CNFTrace.tautological c := by
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,_ | ⟨e,rest⟩⟩⟩⟩
  · rfl
  · simp only [conflicts,List.any_nil,CNFTrace.tautological,List.any_cons,List.contains_cons,
      List.contains_nil,Bool.or_false,oppositeEq]
    exact (opposite_self a).symm
  · have x := opposite_self a
    have y := opposite_self b
    have z := opposite_flip a b
    simp only [conflicts,CNFTrace.tautological,List.any_cons,List.any_nil,List.contains_cons,
      List.contains_nil,Bool.or_false,id,oppositeEq]
    change pairConflict a b = ((pairConflict a a || pairConflict a b) ||
      (pairConflict b a || pairConflict b b))
    rw [x,y,← z]
    cases pairConflict a b <;> rfl
  · have a₀ := opposite_self a
    have b₀ := opposite_self b
    have d₀ := opposite_self d
    have ab := opposite_flip a b
    have ad := opposite_flip a d
    have bd := opposite_flip b d
    simp only [conflicts,CNFTrace.tautological,List.any_cons,List.any_nil,List.contains_cons,
      List.contains_nil,Bool.or_false,id,oppositeEq]
    change (pairConflict b d || (pairConflict a d || pairConflict a b)) =
      ((pairConflict a a || (pairConflict a b || pairConflict a d)) ||
        ((pairConflict b a || (pairConflict b b || pairConflict b d)) ||
          (pairConflict d a || (pairConflict d b || pairConflict d d))))
    rw [a₀,b₀,d₀,← ab,← ad,← bd]
    cases pairConflict a b <;> cases pairConflict a d <;> cases pairConflict b d <;> rfl
  · simp at cap

#print axioms conflicts_exact

end WidthPaper.ReductionComplete.Normalize

