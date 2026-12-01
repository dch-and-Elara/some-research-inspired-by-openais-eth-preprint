import TailSource

namespace WidthPaper.FinalTail

open CNFTrace CNFCompiler CrownCompose Emitter FinalEmitter

theorem checked_schedule_dimensions {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ i, rank i < m)
    (hc : Fintype.card I = m) {B : Nat} (hB : NetLive c rank B)
    {s : SAT3} {z : Bool} {n : Nat}
    (h : positiveInput s z = .nontrivial n (numberSchedule rank m (c.result,c.table))) :
    ∃ x, emitFunctional s z false = some x ∧
      let a := FirstCount c
      let r := guardCount a
      x.n = a+m+payloadSize z n+a+r+payloadSize z (2*a+n)+r ∧
      x.budget = 2*a+n+2*r := by
  obtain ⟨f,x,hlen,hp,hx,_,_⟩ := functional_checked_schedule c rank m hr hm hc hB h
  let g := rawLayoutOf (triangleInstance f 0)
  have hd : (tailFields g m n z).toInstance = some x := by
    simpa [emitFunctional,hp] using hx
  have ha := prefix_helper_count c rank m hr hm hc f hlen
  change helperCount g m = FirstCount c at ha
  have hh : 3*m ≤ g.n := by change 3*m ≤ 3*(m+c.table.length+f.length); omega
  have hbase : g.n+padding g m = FirstCount c+m := by
    have hcount := helperIds_length (inputs := m) (hh.trans (Nat.le_add_right g.n (padding g m)))
    change helperCount g m = _ at hcount
    omega
  obtain ⟨hn,hk,_,_⟩ := layout_fields_of_decode hd
  obtain ⟨hv,ht⟩ := tail_dimensions g m n z
  change (tailFields g m n z).n = _ at hv
  change (tailFields g m n z).k = _ at ht
  refine ⟨x,hx,?_⟩
  dsimp only
  rw [hn,hk,hv,ht,hbase,ha]
  exact ⟨rfl,rfl⟩

/-- Vertex count and threshold agree with the frozen semantic graph on
both nondegenerate targets. The conclusion compares the fields of the
instance actually returned by the numerical decoder. -/
theorem encoded_crown_dimensions (s : SAT3) (z : Bool) (h : live (CanonicalTrace.source s)) :
    ∃ x, emitFunctional (CanonicalTrace.prune s) z false = some x ∧
      x.n = (hardOutput (CanonicalTrace.source s) z h).finite.elems.card ∧
      x.budget = (hardOutput (CanonicalTrace.source s) z h).threshold := by
  let p := CanonicalTrace.source s
  cases z
  · obtain ⟨x,hx,hn,hk⟩ := checked_schedule_dimensions (OneChecked p h) publicRankOne
      (2*p.n+addressWidth p) publicRankOne_injective publicRankOne_bound (publicCardOne ..)
      (one_checked_live p h) (CanonicalTrace.actual_positive_inputs s h).1
    let a := FirstCount (OneChecked p h)
    refine ⟨x,hx,?_,?_⟩
    · rw [one_final_card,hn]
      change a+(2*p.n+addressWidth p)+1+a+guardCount a+1+guardCount a =
        2*a+2*p.n+addressWidth p+2+2*(3*(2*Nat.clog 2 a+1))
      unfold guardCount
      omega
    · rw [hk]
      change 2*a+p.n+2*guardCount a = 2*Fintype.card (Slots a)+(2*Fintype.card (Fin a)+p.n)
      rw [CrownGadget.crown_helper_count,Fintype.card_fin]
      unfold guardCount
      omega
  · obtain ⟨x,hx,hn,hk⟩ := checked_schedule_dimensions (ZeroChecked p h) publicRankZero
      (2*p.n+addressWidth p+1) publicRankZero_injective publicRankZero_bound (publicCardZero ..)
      (zero_checked_live p h) (CanonicalTrace.actual_positive_inputs s h).2
    let a := FirstCount (ZeroChecked p h)
    refine ⟨x,hx,?_,?_⟩
    · rw [zero_final_card,hn]
      change a+(2*p.n+addressWidth p+1)+(3*p.n+1)+a+guardCount a+
          (3*(2*a+p.n)+1)+guardCount a =
        2*a+(2*p.n+addressWidth p+1)+(3*p.n+1)+(3*(2*a+p.n)+1)+2*(3*(2*Nat.clog 2 a+1))
      unfold guardCount
      omega
    · rw [hk]
      change 2*a+p.n+2*guardCount a = 2*Fintype.card (Slots a)+(2*a+p.n)
      rw [CrownGadget.crown_helper_count]
      unfold guardCount
      omega

#print axioms checked_schedule_dimensions
#print axioms encoded_crown_dimensions

end WidthPaper.FinalTail
