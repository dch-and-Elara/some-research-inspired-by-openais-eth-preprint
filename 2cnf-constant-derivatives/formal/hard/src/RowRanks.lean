import RowSchedule

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

def rowCount {W : Type} [DecidableEq W] : Gate W → Nat
  | .const _ => 1
  | .not _ => 2
  | .and a b | .xor a b => if a = b then 2 else 4

theorem gate_row_count {W : Type} [DecidableEq W] (g : Gate W) :
    Fintype.card (GateRow g) = rowCount g := by
  classical
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  cases g with
  | const => simp [Gate.scope,rowCount]
  | not => simp [Gate.scope,rowCount]
  | and a b | xor a b =>
    by_cases h : a = b
    · subst b
      simp [Gate.scope,rowCount]
    · simp [Gate.scope,rowCount,h,Finset.card_insert_of_notMem]

theorem rank_in_range {W : Type} [DecidableEq W] (g : Gate W) (r : GateRow g) :
    rowRank g r < rowCount g := by
  have hb (x : Bool) : bitRank x < 2 := by cases x <;> decide
  cases g with
  | const => exact Nat.zero_lt_succ _
  | not => exact hb _
  | and a b | xor a b =>
    simp only [rowRank,rowCount,binaryRank]
    split
    · exact hb _
    · have hx := hb (rowInput _ r a)
      have hy := hb (rowInput _ r b)
      omega

private theorem bitRank_inj {a b : Bool} (h : bitRank a = bitRank b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

private theorem decode_two_bits {a b c d : Bool}
    (h : 2*bitRank a+bitRank b = 2*bitRank c+bitRank d) : a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem rank_injective {W : Type} [DecidableEq W] (g : Gate W) :
    Function.Injective (rowRank g) := by
  intro a b h
  have value (w : W) (hw : w ∈ g.scope) :
      rowInput g a w = rowInput g b w → a ⟨w,hw⟩ = b ⟨w,hw⟩ := by
    simp only [rowInput,dif_pos hw]
    exact id
  cases g with
  | const c =>
    funext w
    have hf := w.property
    exact (Finset.notMem_empty _ hf).elim
  | not x =>
    funext ⟨w,hw⟩
    have hw' : w = x := by simpa [Gate.scope] using hw
    subst w
    exact value x hw (bitRank_inj h)
  | and x y | xor x y =>
    by_cases he : x = y
    · subst y
      funext ⟨w,hw⟩
      have hw' : w = x := by simpa [Gate.scope] using hw
      subst w
      simp only [rowRank,binaryRank] at h
      exact value x hw (bitRank_inj h)
    · simp only [rowRank,binaryRank,if_neg he] at h
      obtain ⟨hx,hy⟩ := decode_two_bits h
      funext ⟨w,hw⟩
      rcases (show w = x ∨ w = y by simpa [Gate.scope] using hw) with rfl | rfl
      · exact value _ hw hx
      · exact value _ hw hy

noncomputable def rowRankEquiv {W : Type} [DecidableEq W] (g : Gate W) :
    GateRow g ≃ Fin (rowCount g) := by
  let f (r : GateRow g) : Fin (rowCount g) := ⟨rowRank g r,rank_in_range g r⟩
  have hi : Function.Injective f := fun _ _ h => rank_injective g (congrArg Fin.val h)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hi,by rw [gate_row_count,Fintype.card_fin]⟩)

theorem rowRankEquiv_val {W : Type} [DecidableEq W] (g : Gate W) (r : GateRow g) :
    (rowRankEquiv g r).val = rowRank g r := rfl

#print axioms rowRankEquiv_val
#print axioms rank_injective

end WidthPaper.FinalEmitter
