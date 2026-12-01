import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace TwoCNFWidth.PathPayload

/-- Fold the XOR over the two choices of the next vertex, testing the actual
positive edge and an optional zero pin. The initial virtual predecessor is true. -/
def pathParity : List Bool → Bool → Bool
  | [], _ => true
  | pin :: rest, prev =>
    Bool.xor ((prev || false) && pathParity rest false)
      ((!pin && (prev || true)) && pathParity rest true)

theorem three_free (rest : List Bool) (prev : Bool) :
    pathParity (false :: false :: false :: rest) prev = pathParity rest prev := by
  cases prev <;> cases h₀ : pathParity rest false <;> cases h₁ : pathParity rest true <;>
    simp [pathParity,h₀,h₁]

theorem free_period (j : ℕ) (rest : List Bool) (prev : Bool) :
    pathParity (List.replicate (3*j) false ++ rest) prev = pathParity rest prev := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 3*(j+1)=3+3*j by omega, List.replicate_add, List.append_assoc]
    exact (three_free _ prev).trans ih

/-- Full truth-table parity of a path of length 3k+1 (number of vertices). -/
theorem full_path (k : ℕ) : pathParity (List.replicate (3*k+1) false) true = false := by
  rw [List.replicate_add, free_period]
  decide

/-- The full-minus-one ANF coefficient, pinning a vertex numbered 3j+1
among 3(j+r)+1 vertices, is odd, including the two endpoints. -/
theorem pinned_path (j r : ℕ) :
    pathParity (List.replicate (3*j) false ++ true :: List.replicate (3*r) false) true = true := by
  rw [free_period]
  have h := free_period r [] false
  simp only [List.append_nil] at h
  simp [pathParity,h]

#print axioms full_path
#print axioms pinned_path
end TwoCNFWidth.PathPayload
