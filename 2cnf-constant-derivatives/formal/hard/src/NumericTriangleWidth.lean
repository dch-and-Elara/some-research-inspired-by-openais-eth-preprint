import NumericIntervals

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

def actualLive (F : Emitter.WireCNF w) (j : Fin (F.length+w)) : Finset (Fin w) :=
  univ.filter fun v => (Emitter.wireSpan F v).Contains j

open private WidthPaper.Emitter.block WidthPaper.Emitter.wireBlock
  WidthPaper.Emitter.clauseBlock WidthPaper.Emitter.clauseTime from TriangleLayout in
/-- Cardinality of the numeric emitter's actual triangle bags. This counts
all three sites of each active wire and of the one hosted clause. -/
theorem numeric_triangle_bag_limit (F : Emitter.WireCNF w) (k B : Nat)
    (h : ∀ j, (actualLive F j).card ≤ B) :
    ∀ bag ∈ (Emitter.triangleInstance F k).bags, bag.length ≤ 3*B+3 := by
  intro bag hb
  change bag ∈ List.ofFn (Emitter.intervalBag
    (fun v => Emitter.blockSpan F (WidthPaper.Emitter.block v))) at hb
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
  let l : Fin w ↪ Fin (w+F.length) := ⟨WidthPaper.Emitter.wireBlock, by
    intro a b he
    exact Fin.ext (congrArg (fun v : Fin (w+F.length) => v.val) he)⟩
  let C : Finset (Fin (w+F.length)) :=
    if hp : j.val < F.length then {WidthPaper.Emitter.clauseBlock ⟨j.val,hp⟩} else ∅
  let S := (actualLive F j).map l ∪ C
  have hc : C.card ≤ 1 := by unfold C; split <;> simp
  have hs : S.card ≤ B+1 :=
    (card_union_le _ _).trans (by simpa only [card_map] using Nat.add_le_add (h j) hc)
  let e : Fin (3*(w+F.length)) ≃ Fin (w+F.length) × Fin 3 :=
    (finCongr (Nat.mul_comm _ _)).trans finProdFinEquiv.symm
  have he (v : Fin (3*(w+F.length))) : (e v).1 = WidthPaper.Emitter.block v := by
    apply Fin.ext
    rfl
  let bag := Emitter.intervalBag (fun v => Emitter.blockSpan F (WidthPaper.Emitter.block v)) j
  have hnodup : bag.Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnodup, ← card_map e.toEmbedding]
  have hb : bag.toFinset.map e.toEmbedding ⊆ S ×ˢ (univ : Finset (Fin 3)) := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_map.mp ha
    apply mem_product.mpr
    refine ⟨?_,mem_univ _⟩
    change (e v).1 ∈ S
    rw [he]
    have hv' := (Emitter.intervalBag_mem _ _ _).mp (List.mem_toFinset.mp hv)
    by_cases hw : (WidthPaper.Emitter.block v).val < w
    · let r : Fin w := ⟨(WidthPaper.Emitter.block v).val,hw⟩
      have hw' : l r = WidthPaper.Emitter.block v := Fin.ext rfl
      have ha : r ∈ actualLive F j := by
        apply mem_filter.mpr
        exact ⟨mem_univ _,by simpa only [WidthPaper.Emitter.blockSpan,dif_pos hw,r] using hv'⟩
      exact mem_union_left _ (mem_map.mpr ⟨r,ha,hw'⟩)
    · have ht : j.val = (WidthPaper.Emitter.block v).val-w := by
        change (Emitter.blockSpan F (WidthPaper.Emitter.block v)).Contains j at hv'
        simp only [WidthPaper.Emitter.blockSpan,dif_neg hw,Emitter.ClosedSpan.Contains,
          WidthPaper.Emitter.clauseTime] at hv'
        exact Nat.le_antisymm hv'.2 hv'.1
      have hj : j.val < F.length := by
        have := (WidthPaper.Emitter.block v).isLt
        omega
      apply mem_union_right _
      dsimp only [C]
      rw [dif_pos hj,mem_singleton]
      apply Fin.ext
      change (WidthPaper.Emitter.block v).val = w+j.val
      omega
  calc
    _ ≤ (S ×ˢ (univ : Finset (Fin 3))).card := card_le_card hb
    _ ≤ 3*B+3 := by
      rw [card_product,card_univ,Fintype.card_fin]
      omega

#print axioms numeric_triangle_bag_limit

end WidthPaper.FinalEmitter
