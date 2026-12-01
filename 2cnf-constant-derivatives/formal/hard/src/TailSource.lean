import TailWidth
import TailWord

namespace WidthPaper.FinalTail

open CNFTrace CNFCompiler Emitter FinalEmitter

theorem prefix_helper_count {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ i, rank i < m)
    (hc : Fintype.card I = m) (F : WireCNF (m+c.table.length))
    (hl : (typedRowList c).length = F.length) :
    helperCount (rawLayoutOf (triangleInstance F 0)) m = FirstCount c := by
  let g := rawLayoutOf (triangleInstance F 0)
  have hₙ : 3*m ≤ g.n := by
    change 3*m ≤ 3*(m+c.table.length+F.length)
    omega
  have hd := (actual_prefix_dimensions c rank m hr hm hc F hl).2
  change g.n-m+padCount (g.n-m) = FirstCount c at hd
  unfold helperCount
  change (helperIds (g.n+padding g m) m).length = _
  rw [helperIds_length (hₙ.trans (Nat.le_add_right ..)),padding_eq]
  omega

open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter in
/-- The checked schedule and its true physical tail reach the functional
decoder with no discarded records. It states equality of word fields
and the width of the actual output bags. -/
theorem functional_checked_schedule {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ i, rank i < m)
    (hc : Fintype.card I = m) {B : Nat} (hB : NetLive c rank B)
    {s : SAT3} {z : Bool} {n : Nat}
    (h : positiveInput s z = .nontrivial n (numberSchedule rank m (c.result,c.table))) :
    ∃ (F : WireCNF (m+c.table.length)) (x : PathInstance),
      let g := tailFields (rawLayoutOf (triangleInstance F 0)) m n z
      (typedRowList c).length = F.length ∧
      emitPositive s z = some g ∧ emitFunctional s z false = some x ∧
      x.word = fieldsEncode (rawFields g) ∧
      x.width ≤ 3*B+3+2*guardCount (FirstCount c)-1 := by
  let net := numberSchedule rank m (c.result,c.table)
  obtain ⟨F,hF,hmaps⟩ := actual_finite_gateCNF c rank m hr hm
  have hlen : (typedRowList c).length = F.length := by
    simpa only [List.length_map] using (congrArg List.length hmaps).symm
  have hp := emitPositive_tail h
  have hw : net.inputs+net.gates.size = m+c.table.length := by simp [net,numberSchedule]
  rw [hw,hF,Option.map_some,rawLayoutOf_eq,tail_exact] at hp
  let b := rawLayoutOf (triangleInstance F 0)
  let g := tailFields b m n z
  have hn : 3*m ≤ b.n := by change 3*m ≤ 3*(m+c.table.length+F.length); omega
  obtain ⟨x,hx⟩ := bounded_decode g (tail_bounded _ _ _ _ (raw_of_instance_bounded _) hn)
  have hbag := numeric_triangle_bag_limit F 0 B
    (numbered_triangle_live c rank m hr hm hc hB F hmaps)
  have hbag' : ∀ ds ∈ b.bags.toList, ds.length ≤ 3*B+3 := by
    intro ds hds
    change ds ∈ ((triangleInstance F 0).bags.map (List.map Fin.val)).toArray.toList at hds
    rw [List.toList_toArray] at hds
    obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hds
    simpa only [List.length_map] using hbag bs hbs
  have hwidth := tail_decoded_width hx (by omega : 2 ≤ 3*B+3) hbag'
  rw [prefix_helper_count c rank m hr hm hc F hlen] at hwidth
  exact ⟨F,x,hlen,hp,by simp [emitFunctional,hp]; exact hx,(decoded_word hx).1,hwidth⟩

theorem unchecked_encoded_width (s : SAT3) (z : Bool) (h : live (CanonicalTrace.source s)) :
    ∃ x, emitFunctional (CanonicalTrace.prune s) z false = some x ∧
      x.width ≤ 173+39*(Nat.log 2 (s.word.length+2)+1) := by
  obtain ⟨h₁,h₀,hq⟩ := canonical_crown_logs s h
  let p := CanonicalTrace.source s
  cases z
  · obtain ⟨F,x,_,_,hx,_,hb⟩ := functional_checked_schedule (OneChecked p h) publicRankOne
      (2*p.n+addressWidth p) publicRankOne_injective publicRankOne_bound (publicCardOne ..)
      (one_checked_live p h) (CanonicalTrace.actual_positive_inputs s h).1
    refine ⟨x,hx,hb.trans ?_⟩
    unfold guardCount
    dsimp only [p] at hb ⊢
    omega
  · obtain ⟨F,x,_,_,hx,_,hb⟩ := functional_checked_schedule (ZeroChecked p h) publicRankZero
      (2*p.n+addressWidth p+1) publicRankZero_injective publicRankZero_bound (publicCardZero ..)
      (zero_checked_live p h) (CanonicalTrace.actual_positive_inputs s h).2
    refine ⟨x,hx,hb.trans ?_⟩
    unfold guardCount
    dsimp only [p] at hb ⊢
    omega

theorem checked_encoded_width (s : SAT3) (z : Bool) (h : live (CanonicalTrace.source s))
    {out : Word} (he : CanonicalTrace.emitWord s.word z false = some out) :
    ∃ x : PathInstance, x.word = out ∧ x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧
      x.width ≤ 173+39*(Nat.log 2 (s.word.length+2)+1) := by
  rw [CanonicalTrace.emitWord_encoded] at he
  cases hx : checkedEmitter (CanonicalTrace.prune s) z false with
  | none => simp [hx] at he
  | some x =>
    have hf := checked_positive_functional hx
    obtain ⟨y,hy,hwidth⟩ := unchecked_encoded_width s z h
    have eq := Option.some.inj (hf.symm.trans hy)
    subst y
    obtain ⟨hv,hu,hp⟩ := checkedEmitter_sound hx
    exact ⟨x,by simpa [hx] using he,hv,hp,hu,hwidth⟩

theorem encoded_width_all (s : SAT3) (z : Bool) {out : Word}
    (he : CanonicalTrace.emitWord s.word z false = some out) :
    ∃ x : PathInstance, x.word = out ∧ x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧
      x.width ≤ 173+39*(Nat.log 2 (s.word.length+2)+1) := by
  classical
  by_cases hl : live (CanonicalTrace.source s)
  · exact checked_encoded_width s z hl he
  · let p := CanonicalTrace.source s
    have hfix : ∃ b, positiveInput (CanonicalTrace.prune s) z = .fixed b := by
      change ∃ b, (if [] ∈ normalized p then PositiveInput.fixed false
        else if h : 1 < (normalized p).length then
          PositiveInput.nontrivial p.n (scheduledNet p z (Nat.zero_lt_of_lt h))
        else PositiveInput.fixed true) = PositiveInput.fixed b
      by_cases ha : [] ∈ normalized p
      · exact ⟨false,if_pos ha⟩
      · have hb : ¬ 1 < (normalized p).length := fun h => hl ⟨ha,h⟩
        exact ⟨true,by rw [if_neg ha,dif_neg hb]⟩
    obtain ⟨b,hb⟩ := hfix
    have hw : (fixedInstance z b).word = out := Option.some.inj ((fixed_word_fields hb).symm.trans he)
    have hs := fixed_structure z b
    exact ⟨_,hw,fixed_path z b,hs.1,hs.2.1,hs.2.2.2.2.trans (by omega)⟩

#print axioms encoded_width_all
#print axioms checked_encoded_width
#print axioms prefix_helper_count
#print axioms functional_checked_schedule
#print axioms unchecked_encoded_width

end WidthPaper.FinalTail
