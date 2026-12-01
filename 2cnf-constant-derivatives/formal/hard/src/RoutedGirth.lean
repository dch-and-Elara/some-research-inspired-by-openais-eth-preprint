import SignedPorts
import SignedGirth

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift

def next {n : Nat} (i : Fin n) : Fin n :=
  if h : i.val+1 < n then ⟨i.val+1,h⟩ else ⟨0,by have := i.isLt; omega⟩

def prev {n : Nat} (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨n-1,by have := i.isLt; omega⟩ else ⟨i.val-1,by have := i.isLt; omega⟩

theorem next_prev {n : Nat} (i : Fin n) : next (prev i) = i := by
  have hi := i.isLt
  by_cases hz : i.val=0
  · have hnot : ¬ n-1+1<n := by omega
    apply Fin.ext
    simp [prev,hz,next,hnot]
  · apply Fin.ext
    simp [prev,hz,next,Nat.sub_add_cancel (show 1 ≤ i.val by omega)]

private theorem prev_ne_next {n : Nat} (hn : 3 ≤ n) (i : Fin n) :
    prev i ≠ next i := by
  intro h
  have hv := congrArg Fin.val h
  unfold prev next at hv
  split at hv <;> split at hv <;> simp only at hv <;> have := i.isLt <;> omega

variable {V : Type} [DecidableEq V] [Fintype V] {L : Nat}

/-- Every ordinary simple cyclic ordering of vertices is at least this long.
The successor of the last index is zero, so the closing edge is included. -/
def HasGirthAtLeast (F : Formula (CycleCopy V L)) (g : Nat) : Prop :=
  ∀ (k : Nat), 3 ≤ k → ∀ f : Fin k → CycleCopy V L, Function.Injective f →
    (∀ i, primalAdj F (f i) (f (next i))) → g ≤ k

theorem girth_from_spacing (ports : List (PortEdge V L)) (hn : (endpoints ports).Nodup)
    (g : Nat) (hg : 3 ≤ g) (hB : g+1 ≤ L+1)
    (spacing : ∀ a ∈ endpoints ports, ∀ b ∈ endpoints ports, a.1=b.1 →
        a≠b → g ≤ distance (L+1) a.2.val b.2.val) :
    HasGirthAtLeast (portCycleFormula ports) g := by
  classical
  intro k hk f inj adj
  let S := Finset.univ.image f
  have hS : S.Nonempty := ⟨f ⟨0, by omega⟩, Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have neighbors (a : CycleCopy V L) (ha : a ∈ S) : ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧
        primalAdj (portCycleFormula ports) a b ∧ primalAdj (portCycleFormula ports) a c := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    refine ⟨f (prev i), Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,
      f (next i), Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,
      fun h => prev_ne_next hk i (inj h), ?_, adj i⟩
    have h := adj (prev i)
    rw [next_prev] at h
    exact h.symm
  have bound := small_minimum_degree_two_impossible ports hn g hg hB spacing S hS neighbors
  simpa [S, Finset.card_image_of_injective _ inj] using bound

variable (old : List (V × V)) {s Δ : Nat}
variable (stride : 2 ≤ s) (fits : ∀ v, degree old v ≤ Δ) (size : L+1 = block s Δ)

private theorem endpoint_is_route {x : CycleCopy V L}
    (hx : x ∈ endpoints (routes old stride fits size)) :
    ∃ i : Fin old.length, ∃ side : Bool, x = route old stride fits size i side := by
  obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h | h
  · exact ⟨i,false,h⟩
  · exact ⟨i,true,h⟩

theorem routed_girth (g : Nat) (hg : 3 ≤ g) (hstride : g+1 ≤ s) (hB : g+1 ≤ L+1) :
    HasGirthAtLeast (portCycleFormula (routes old stride fits size)) g := by
  apply girth_from_spacing _ (endpoints_nodup old stride fits size) _ hg hB
  intro x hx y hy same distinct
  obtain ⟨i,a,rfl⟩ := endpoint_is_route old stride fits size hx
  obtain ⟨j,b,rfl⟩ := endpoint_is_route old stride fits size hy
  have ne : (i,a) ≠ (j,b) := fun eq =>
    distinct (congrArg (fun p : Fin old.length × Bool => route old stride fits size p.1 p.2) eq)
  unfold distance
  split
  · rename_i h
    have gap := routing_spacing old stride fits size i j a b same ne h
    omega
  · have gap := routing_wrap old stride fits size i j a b
    omega

#print axioms girth_from_spacing
#print axioms routed_girth
end WidthPaper.SignedLift

