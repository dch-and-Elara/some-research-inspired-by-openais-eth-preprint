import Endpoints
import ZeroCrownEndpoint

namespace WidthPaper

open CopyParity CopyParity.CNF
open CrownCompose

local instance protectedVertexDecidableEq {m : Nat} {β : Type} [DecidableEq β] :
    DecidableEq (Vert m β) :=
  inferInstanceAs (DecidableEq ((Fin m ⊕ (Fin m ⊕ β)) ⊕ (Option (Fin (Nat.clog 2 m) × Bool) × Fin 3)))

abbrev ProtectedOuterVertex (m : Nat) (β : Type) (K₁ : Nat) :=
  (Vert m β ⊕ Fin (3*K₁+1)) ⊕ Slots m

noncomputable def protectedOuterEdges {m : Nat} {β : Type} [Fintype β] [DecidableEq β]
    (E : Finset (InnerOld m β × InnerOld m β)) (K₁ : Nat) :
    Finset (ProtectedOuterVertex m β K₁ × ProtectedOuterVertex m β K₁) := by
  exact Crown.edges (CNFCompiler.oldHelper (CNFCompiler.bareHelper : Slots m ↪ Vert m β))
    (CNFCompiler.sumEdges (CNFCompiler.compressedBare E) (CNFCompiler.pathEdges (3*K₁+1)))

/-- The signed zero-target input uses the actual outer graph with its protected
path. Its decision equals the decision on the first, conceptual dense crown. -/
theorem emitted_protected_zero_iff_dense {m L n : Nat} {β : Type} [Fintype β] [DecidableEq β]
    (E : Finset (InnerOld m β × InnerOld m β))
    (hodd : Odd m) (hi : 2 ≤ m) (hE : Crown.DistinctEdges E) (K₁ : Nat)
    (number : CycleCopy (ProtectedOuterVertex m β K₁) L ≃ Fin n)
    (ports : List (PortEdge (ProtectedOuterVertex m β K₁) L))
    (hports : ports ≠ []) (he : CNFLayout.PortEdgesAgree (protectedOuterEdges E K₁) ports)
    (F : Formula (CycleCopy (ProtectedOuterVertex m β K₁) L))
    (hF : F.Perm (portCycleFormula ports))
    (bags : List (List (CycleCopy (ProtectedOuterVertex m β K₁) L))) :
    let K := 2 * Fintype.card (Slots m) + K₁
    (formulaInstance number F ((L+1)*K) bags).yes 0 ↔
      Crown.BoundedDerivative (Crown.truth (Crown.edges innerHelper E)) 0 K₁ := by
  let K := 2 * Fintype.card (Slots m) + K₁
  have h := emitted_compilerGraph_iff _ number ports hports he F hF bags K true
  exact h.trans (by simpa only [protectedOuterEdges] using
    CNFCompiler.compressed_protected_zero_iff E hodd hi hE K₁)

end WidthPaper

#print axioms CNFCompiler.protected_zero_transfer
#print axioms CNFCompiler.compressed_protected_zero_iff
#print axioms WidthPaper.emitted_protected_zero_iff_dense
