import CanonicalCuts
import LogDimensions

open Finset CNFTrace CNFCompiler CrownCompose

namespace WidthPaper.FinalEmitter

def NetLive {I : Type} [Fintype I] [DecidableEq I] (c : Checked I) (rank : I → Nat)
    (b : Nat) : Prop :=
  let rs := orderByKey (gateClauseRank c)
  let ws := orderByKey (Sum.elim rank
    (fun j : Fin c.table.length => Fintype.card I+j.val))
  ∀ j, (gateLive (gateCNF c.gates c.out) rs ws j).card ≤ b

theorem one_checked_live (p : SAT3) (h : live p) :
    NetLive (OneChecked p h) publicRankOne (addressWidth p+10) := by
  apply net_live_bound (OneChecked p h) publicRankOne (by omega)
  · exact one_address_cut p (Nat.zero_lt_of_lt h.2)
  · let pins := onePins p.n (addressWidth p)
    obtain ⟨_,_,_,hp⟩ := programOne_phases pins sharedOne_address
      (rowClause p (Nat.zero_lt_of_lt h.2)) []
    exact hp

theorem zero_checked_live (p : SAT3) (h : live p) :
    NetLive (ZeroChecked p h) publicRankZero (addressWidth p+11) := by
  apply net_live_bound (ZeroChecked p h) publicRankZero (by omega)
  · exact zero_address_cut p (Nat.zero_lt_of_lt h.2)
  · let pins := zeroPins p.n (addressWidth p)
    obtain ⟨_,_,_,hp⟩ := programZero_phases pins sharedZero_address _ sharedZero_tag
      (rowClause p (Nat.zero_lt_of_lt h.2)) []
    exact hp

def BagLine.Fits {V : Type} {E : Finset (V × V)} (p : BagLine E) (B : Nat) : Prop :=
  ∀ i, (p.bags i).card ≤ B

theorem BagLine.fits_weaken {V : Type} {E : Finset (V × V)} {p : BagLine E} {A B : Nat}
    (h : p.Fits A) (hab : A ≤ B) : p.Fits B := fun i => (h i).trans hab

theorem BagLine.fits_cast {V : Type} {E F : Finset (V × V)} (he : E = F)
    {p : BagLine E} {B : Nat} (h : p.Fits B) : (he ▸ p : BagLine F).Fits B := by
  subst F
  exact h

theorem BagLine.fits_mpr {V : Type} {E F : Finset (V × V)} (he : F = E)
    {p : BagLine E} {B : Nat} (h : p.Fits B) :
    (Eq.mpr (congrArg (fun edges => BagLine edges) he) p).Fits B := by
  subst F
  exact h

theorem BagLine.fits_dependent_mpr {D : Type*} (V : D → Type)
    (E : (d : D) → Finset (V d × V d)) {a b : D} (he : b = a)
    {p : BagLine (E a)} {B : Nat} (h : p.Fits B) :
    (Eq.mpr (congrArg (fun d => BagLine (E d)) he) p).Fits B := by
  subst b
  exact h

theorem BagLine.fits_rename {V W : Type} {E : Finset (V × V)} {p : BagLine E}
    {B : Nat} (h : p.Fits B) (e : V ≃ W) : (p.rename e).Fits B := by
  intro i
  simpa [BagLine.rename] using h i

theorem BagLine.fits_join {V W : Type} [DecidableEq V] [DecidableEq W]
    {E : Finset (V × V)} {F : Finset (W × W)} {p : BagLine E} {q : BagLine F}
    {B : Nat} (h₁ : p.Fits B) (h₂ : q.Fits B) : (p.join q).Fits B := by
  intro i
  change (if h : i.val < p.count then (p.bags ⟨i.val,h⟩).map Function.Embedding.inl
    else (q.bags ⟨i.val-p.count,by have hh : i.val < p.count+q.count := i.isLt; omega⟩).map Function.Embedding.inr).card ≤ B
  split <;> rw [card_map]
  · exact h₁ _
  · exact h₂ _

theorem BagLine.fits_restrict {V : Type} {E F : Finset (V × V)} {p : BagLine E} {B : Nat}
    (h : p.Fits B) (hf : F ⊆ E) : (p.restrictEdges hf).Fits B := h

theorem BagLine.fits_broadcast {V H : Type} [Fintype H] {E : Finset (V × V)} {p : BagLine E}
    {B : Nat} (hb : p.Fits B) (hp : 0 < p.count) (F : Finset ((V ⊕ H) × (V ⊕ H)))
    (h : ∀ u v, (Sum.inl u, Sum.inl v) ∈ F → (u,v) ∈ E) :
    (p.broadcast hp F h).Fits (B+Fintype.card H) := by
  intro i
  change (TwoCNFWidth.broadcastBags p.bags i).card ≤ _
  rw [TwoCNFWidth.broadcast_bag_card]
  exact Nat.add_le_add_right (hb i) _

theorem fullLine_fits {m tail : Nat} {β : Type} [Fintype β] [DecidableEq β]
    {E : Finset (InnerOld m β × InnerOld m β)} {F : Finset (Fin tail × Fin tail)}
    {p : BagLine E} {q : BagLine F} (ht : 0 < q.count) {B : Nat} (hone : 1 ≤ B)
    (hp : p.Fits B) (hq : q.Fits B) :
    (fullLine p q ht).Fits (B+2*(3*(2*Nat.clog 2 m+1))) := by
  classical
  unfold fullLine
  dsimp only
  have hs : Fintype.card (Slots m ⊕ Slots m) = 2*(3*(2*Nat.clog 2 m+1)) := by
    simp only [Fintype.card_sum,CrownGadget.crown_helper_count]
    omega
  rw [← hs]
  apply BagLine.fits_cast
  apply BagLine.fits_rename
  apply BagLine.fits_broadcast
  apply BagLine.fits_join _ hq
  unfold coreLine
  exact BagLine.fits_restrict
    (BagLine.fits_join (BagLine.fits_weaken (p := isolatedLine m) (isolatedLine m).card_le hone) hp) _

theorem normalLine_fits {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (ord : Helpers c ≃ Fin (FirstCount c)) {b : Nat}
    (h : (netLine c rank).Fits b) (h₂ : 2 ≤ b) : (normalLine c rank ord).Fits b := by
  unfold normalLine
  exact BagLine.fits_rename (BagLine.fits_join h
    (BagLine.fits_weaken (p := pathLine _) (pathLine _).card_le h₂)) _

theorem netLine_fits {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) {b : Nat} (h : NetLive c rank b) :
    (netLine c rank).Fits (3*b+3) :=
  gateLine_width_of_live _ _ _ h

theorem isolated_fits {n B : Nat} (h : 1 ≤ B) : (isolatedLine n).Fits B :=
  BagLine.fits_weaken (p := isolatedLine n) (A := 1) (isolatedLine n).card_le h

theorem path_fits {n B : Nat} (h : 2 ≤ B) : (pathLine n).Fits B :=
  BagLine.fits_weaken (p := pathLine n) (A := 2) (pathLine n).card_le h

private theorem one_line_fits (p : SAT3) (h : live p) :
    (oneLine p h).Fits
      (3*(addressWidth p+10)+3+2*(3*(2*Nat.clog 2 (FirstCount (OneChecked p h))+1))) := by
  unfold oneLine
  simp only [id_eq]
  refine BagLine.fits_mpr (one_crown_is_compressedFor _ (oneBase_distinct _ _)) ?_
  apply fullLine_fits
  · omega
  · apply BagLine.fits_cast
    apply BagLine.fits_rename
    apply BagLine.fits_join
    · apply normalLine_fits
      · exact netLine_fits _ _ (one_checked_live p h)
      · omega
    · exact isolated_fits (by omega)
  · exact isolated_fits (by omega)

private theorem zero_line_fits (p : SAT3) (h : live p) :
    (zeroLine p h).Fits
      (3*(addressWidth p+11)+3+2*(3*(2*Nat.clog 2 (FirstCount (ZeroChecked p h))+1))) := by
  unfold zeroLine
  simp only [id_eq]
  refine BagLine.fits_mpr (zero_crown_is_compressedFor _ _) ?_
  apply fullLine_fits
  · omega
  · apply BagLine.fits_rename
    apply BagLine.fits_join
    · apply normalLine_fits
      · exact netLine_fits _ _ (zero_checked_live p h)
      · omega
    · exact path_fits (by omega)
  · exact path_fits (by omega)

/-- The preexisting supplied bags of both canonical targets have size
O(log L), in terms of the raw word length. -/
theorem canonical_line_log (s : SAT3) (z : Bool) :
    (actualLine (CanonicalTrace.source s) z).Fits (174+39*(Nat.log 2 (s.word.length+2)+1)) := by
  classical
  unfold actualLine
  split
  next he =>
    cases z
    · dsimp only
      refine BagLine.fits_dependent_mpr PositiveOutput.Vertex PositiveOutput.clauses
        (a := fixedOutput false false) (b := compile (CanonicalTrace.source s) false)
        (by simp [compile,he]) ?_
      exact path_fits (by omega)
    · dsimp only
      refine BagLine.fits_dependent_mpr PositiveOutput.Vertex PositiveOutput.clauses
        (a := fixedOutput true false) (b := compile (CanonicalTrace.source s) true)
        (by simp [compile,he]) ?_
      exact path_fits (by omega)
  next he =>
    split
    next hl =>
      obtain ⟨h₁,h₀,ha⟩ := canonical_crown_logs s hl
      cases z <;> dsimp only <;>
        refine BagLine.fits_mpr rfl ?_ <;>
        refine BagLine.fits_dependent_mpr PositiveOutput.Vertex PositiveOutput.clauses (if_neg he) ?_ <;>
        refine BagLine.fits_dependent_mpr PositiveOutput.Vertex PositiveOutput.clauses (dif_pos hl) ?_
      · exact BagLine.fits_weaken (one_line_fits _ hl) (by omega)
      · exact BagLine.fits_weaken (zero_line_fits _ hl) (by omega)
    next hl =>
      cases z <;> dsimp only <;>
        refine BagLine.fits_mpr rfl ?_ <;>
        refine BagLine.fits_dependent_mpr PositiveOutput.Vertex PositiveOutput.clauses (if_neg he) ?_
      · refine BagLine.fits_dependent_mpr PositiveOutput.Vertex PositiveOutput.clauses
          (a := fixedOutput false true)
          (b := if h : live (CanonicalTrace.source s) then hardOutput (CanonicalTrace.source s) false h
                  else fixedOutput false true) (dif_neg hl) ?_
        exact path_fits (by omega)
      · refine BagLine.fits_dependent_mpr PositiveOutput.Vertex PositiveOutput.clauses
          (a := fixedOutput true true)
          (b := if h : live (CanonicalTrace.source s) then hardOutput (CanonicalTrace.source s) true h
                  else fixedOutput true true) (dif_neg hl) ?_
        exact path_fits (by omega)

theorem canonical_positive_log_width (s : SAT3) (z : Bool) :
    (positiveInstance s z).width ≤ 173+39*(Nat.log 2 (s.word.length+2)+1) := by
  let p := CanonicalTrace.source s
  let B := 174+39*(Nat.log 2 (s.word.length+2)+1)
  have hb := canonical_line_log s z
  have hw : (positiveInstance s z).width ≤ B-1 := by
    apply width_of_bag_bound
    intro bag hbag
    change bag ∈ (tracePositive p z (bagWords (actualLine p z) (numberOutput p z))).bags at hbag
    rw [trace_positive_bags] at hbag
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hbag
    simpa [Finset.length_sort] using hb i
  exact hw.trans (by dsimp [B]; omega)

#print axioms one_checked_live
#print axioms zero_checked_live
#print axioms canonical_line_log
#print axioms canonical_positive_log_width

end WidthPaper.FinalEmitter
