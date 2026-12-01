import GraphWidth
import Growth
import CNFCompiler
import Mathlib.Data.Finset.Prod

open Finset

namespace CNFLayout

/-- The emitted compiler bags consist of live wires' triples and the
private clause triangle at that clause's own snapshot. -/
noncomputable def compilerBags {V C I : Type*} [Fintype C] [DecidableEq I]
    (live : I → Finset V) (host : C → I) (i : I) : Finset (CNFCompiler.Vertex V C) :=
  ((live i).disjSum (univ.filter fun c => host c = i)) ×ˢ univ

theorem compiler_bags_cover {V C I : Type*} [Fintype V] [Fintype C] [LinearOrder I]
    (clauses : C → CNFCompiler.Clause V) (live : I → Finset V) (host : C → I)
    (hv : ∀ v, ∃ i, v ∈ live i)
    (hi : ∀ v i j k, i ≤ j → j ≤ k → v ∈ live i → v ∈ live k → v ∈ live j)
    (hc : ∀ c l, l ∈ clauses c → l.1 ∈ live (host c)) :
    TwoCNFWidth.Covers (fun u v => (u,v) ∈ CNFCompiler.positiveEdges clauses)
      (compilerBags live host) := by
  classical
  have hwire (t : I) (v : V) (p : Fin 3) :
      (Sum.inl v, p) ∈ compilerBags live host t ↔ v ∈ live t := by simp [compilerBags]
  have hpriv (t : I) (c : C) (p : Fin 3) :
      (Sum.inr c, p) ∈ compilerBags live host t ↔ host c = t := by simp [compilerBags]
  have hvertex : ∀ x : CNFCompiler.Wire V C, ∃ i, ∀ p : Fin 3, (x,p) ∈ compilerBags live host i := by
    intro x
    cases x with
    | inl v =>
      obtain ⟨i,h⟩ := hv v
      exact ⟨i, fun p => (hwire i v p).mpr h⟩
    | inr c => exact ⟨host c,fun p => (hpriv _ _ p).mpr rfl⟩
  constructor
  · rintro ⟨x,p⟩
    obtain ⟨i, hx⟩ := hvertex x
    exact ⟨i, hx p⟩
  · intro u v he
    rcases (CNFCompiler.mem_positiveEdges clauses (u,v)).mp he with ⟨w,hw⟩ | ⟨c,l,hl,heq⟩
    · obtain ⟨i,hwi⟩ := hvertex w
      simp [CNFCompiler.triEdges] at hw
      rcases hw with h | h | h <;>
        exact ⟨i, h.1.symm ▸ hwi _, h.2.symm ▸ hwi _⟩
    · cases heq
      exact ⟨host c, (hwire _ _ _).mpr (hc c l hl), (hpriv _ _ _).mpr rfl⟩
  · rintro ⟨w,p⟩ i j k hij hjk hfirst hlast
    cases w with
    | inl v => exact (hwire _ _ _).mpr (hi v i j k hij hjk ((hwire _ _ _).mp hfirst)
        ((hwire _ _ _).mp hlast))
    | inr c =>
      have h1 := (hpriv _ _ _).mp hfirst
      have h2 := (hpriv _ _ _).mp hlast
      exact (hpriv _ _ _).mpr (le_antisymm (h2 ▸ hjk) (h1 ▸ hij) |>.symm)

theorem compiler_bags_card {V C I : Type*} [Fintype C] [DecidableEq I]
    (live : I → Finset V) (host : C → I) (hhost : Function.Injective host) (i : I) :
    (compilerBags live host i).card ≤ 3 * (live i).card + 3 := by
  have hf : (univ.filter fun c => host c = i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact hhost ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  unfold compilerBags
  rw [card_product, card_disjSum, card_univ, Fintype.card_fin]
  omega

theorem live_interval {V I : Type*} [Fintype V] [LinearOrder I]
    (first last : V → I) (v : V) (t : I) :
    v ∈ (univ : Finset V).filter (fun x => first x ≤ t ∧ t ≤ last x) ↔
      first v ≤ t ∧ t ≤ last v := by
  simp

/-- The actual final relation keeps only old edges between old vertices.
Its rectangle slots have exactly the logarithmic footprint of Cover. -/
theorem rectangle_layout {V I : Type*} [LinearOrder I] [Nonempty I] (m : ℕ)
    {base : V → V → Prop} {bags : I → Finset V} (h : TwoCNFWidth.Covers base bags)
    (r : CrownGadget.CrownRectangle m → CrownGadget.Rectangle V) :
    TwoCNFWidth.Covers (TwoCNFWidth.FinalEdge base r) (TwoCNFWidth.broadcastBags bags) ∧
    ∀ i, (TwoCNFWidth.broadcastBags
      (H := (CrownGadget.CrownRectangle m × Fin 3) ⊕ (CrownGadget.CrownRectangle m × Fin 3))
      bags i).card = (bags i).card + 2 * (3 * (2 * Nat.clog 2 m + 1)) :=
  ⟨TwoCNFWidth.final_path r h, fun i => TwoCNFWidth.final_bag_card bags i m⟩

/-- An exponential bound on the helper count in log-size units is enough
to bound the emitted bag width, without a monotonicity premise on the family. -/
theorem signed_width_le_log_units {h m d w : ℕ} (hm : m ≤ 2 ^ (16 * h))
    (hd : d ≤ 4 + 3 * h) (hw : w ≤ 3 * (d + 20) + 3 + 2 * (3 * (2 * Nat.clog 2 m + 1))) :
    2 * w ≤ 402 * h + 162 := by
  have hh := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hm
  omega

/-- A supplied logarithmic path-width bound feeds the subexponential
complexity calculation in Growth, including families of bounded width. -/
theorem solver_exponent {a width : ℕ → ℕ} {C : ℕ} (hC : 0 < C)
    (hsub : ∀ j : ℕ, 0 < j → ∃ L, ∀ w, L ≤ w → j * a w ≤ w)
    (hw : ∀ n, width n ≤ C * Nat.log 2 n) :
    ∀ k : ℕ, 0 < k → ∃ N, ∀ n ≥ N, ((2 : ℕ) ^ (a (width n))) ^ k ≤ n :=
  TwoCNFWidth.inner_exponent_subpolynomial a width C hC hsub hw

end CNFLayout
