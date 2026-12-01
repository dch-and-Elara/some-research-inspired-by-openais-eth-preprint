import GraphPath
import ProtectedProduct

namespace CNFCompiler

open Finset Crown CrownCompose
open TwoCNFWidth.PathPayload

theorem actual_path_full (k : ℕ) :
    anfOf (truth (pathEdges (3*k+1))) univ = 0 := by
  let pins := List.replicate (3*k+1) false
  have hL : pins.length = 3*k+1 := List.length_replicate
  have hA : allowed pins = univ := by
    ext i
    simp [allowed,pins]
  have hpar : pathParity pins true = false := full_path k
  have h : anfOf (truth (pathEdges pins.length)) univ = 0 := by
    simpa [hA,hpar,b] using actual_path_anf pins
  exact Eq.mp (congrArg (fun n => anfOf (truth (pathEdges n)) univ = 0) hL) h

private theorem pins_get (l r : ℕ)
    (i : Fin (List.replicate (3*l) false ++ true :: List.replicate (3*r) false).length) :
    (List.replicate (3*l) false ++ true :: List.replicate (3*r) false).get i =
      decide (i.val = 3*l) := by
  rw [List.get_eq_getElem]
  by_cases hi : i.val < 3*l
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_replicate]
    simp [Nat.ne_of_lt hi]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate]
    by_cases hz : i.val = 3*l
    · have h : i.val - 3*l = 0 := by omega
      simp [hz]
    · have h : i.val - 3*l = (i.val - (3*l+1))+1 := by omega
      simp [h,hz,List.getElem_cons_succ]

theorem actual_path_pinned (l r N : ℕ) (hN : N = 3*(l+r)+1)
    (v : Fin N) (hv : v.val = 3*l) :
    anfOf (truth (pathEdges N)) (univ.erase v) = 1 := by
  let pins := List.replicate (3*l) false ++ true :: List.replicate (3*r) false
  have hpN : N = pins.length := by simp [pins]; omega
  clear hN
  subst N
  have hpin : allowed pins = univ.erase v := by
    ext i
    simp only [allowed,mem_filter,mem_univ,true_and,mem_erase,and_true]
    rw [show pins.get i = decide (i.val = 3*l) from pins_get l r i]
    simp [Fin.ext_iff,hv]
  have hpar : pathParity pins true = true := pinned_path l r
  simpa [hpin,hpar,b] using actual_path_anf pins

/-- No uncovered set of the actual positive path fits in the residual budget. -/
theorem actual_path_budget (k : ℕ) (A : Finset (Fin (3*k+1)))
    (hA : NoCover (anfOf (truth (pathEdges (3*k+1)))) A) : k < A.card := by
  let e : Fin (k+1) ↪ Fin (3*k+1) :=
    ⟨fun j => ⟨3*j.val, by have := j.isLt; omega⟩,
      fun a b h => Fin.ext (by have hh := congrArg Fin.val h; change 3*a.val = 3*b.val at hh; omega)⟩
  have hsub : univ.map e ⊆ A := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_map.mp hv
    by_contra hj
    have hj' : A ⊆ univ.erase (e j) := subset_erase.mpr ⟨subset_univ _,hj⟩
    have h := hA _ hj'
    have hN : 3*k+1 = 3*(j.val + (k-j.val))+1 := by have := j.isLt; omega
    rw [actual_path_pinned j.val (k-j.val) _ hN (e j) rfl] at h
    exact one_ne_zero h
  have hc := card_le_card hsub
  simpa using hc

end CNFCompiler
