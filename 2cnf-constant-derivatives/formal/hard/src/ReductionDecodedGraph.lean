import ReductionLayerTransport

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace WidthPaper.ReductionComplete

open Finset CNFTrace CNFCompiler CrownCompose Emitter FinalTail FinalEmitter

/-- The real decoded tail has the graph of the compressed construction,
with the actual numeric index of every helper, marker and payload. -/
theorem decoded_two_crowns {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ i, rank i < m)
    (hc : Fintype.card I = m) (f : WireCNF (m+c.table.length))
    (hf : f.map (fun lits => (lits.map rawLiteral).toFinset) =
      (typedRowList c).map (numberedClause c rank m))
    (hl : (typedRowList c).length = f.length)
    (n : Nat) (z : Bool) (x : PathInstance)
    (hx : (tailFields (rawLayoutOf (triangleInstance f 0)) m n z).toInstance = some x) :
    ∃ order : Helpers c ≃ Fin (FirstCount c),
      let p := payloadSize z n
      let q := payloadSize z (2*FirstCount c+n)
      let e := Equiv.sumAssoc (Fin (FirstCount c)) I (Fin p)
      let G := relabelEdges e.toEmbedding (sumEdges (normalGraph c order) (payloadEdges z n))
      ∃ number : Out (FirstCount c) (I ⊕ Fin p) q ≃ Fin x.n,
        Presents (fun i => (number i).val)
          (compressedFor G (payloadEdges z (2*FirstCount c+n))) (x.clauses.map rawPair) := by
  let g := rawLayoutOf (triangleInstance f 0)
  let a := g.n+padding g m
  let hs := helperIds a m
  let p := payloadSize z n
  let q := payloadSize z (2*FirstCount c+n)
  let q' := payloadSize z (2*hs.length+n)
  let r := guardCount hs.length
  let pubFn (i : I) : Fin m := ⟨rank i,hm i⟩
  have pubInj : Function.Injective pubFn := fun _ _ h => hr (congrArg Fin.val h)
  let pub : I ≃ Fin m :=
    Equiv.ofBijective pubFn ((Fintype.bijective_iff_injective_and_card pubFn).mpr
      ⟨pubInj,by simpa using hc⟩)
  have ha : 3*m ≤ a := by dsimp [a,g,rawLayoutOf,triangleInstance,spanInstance]; omega
  have he : paddedCount c m f.length = a := by
    change g.n + padCount (Fintype.card (GateHidden c)) = g.n + padding g m
    rw [show padding g m = padCount (Fintype.card (GateHidden c)) by
      rw [padding_eq]
      exact congrArg padCount (actual_prefix_dimensions c rank m hr hm hc f hl).1]
  let prenumber := (paddedNumber c rank m hr hm hc hl).trans (finCongr he)
  have hcount : hs.length = FirstCount c := prefix_helper_count c rank m hr hm hc f hl
  have pp : ∀ i, (prenumber (rawPublic c i)).val = 3*(pub i).val :=
    paddedNumber_public c rank m hr hm hc hl
  let es := g.edges.toList ++ ((pathPairs g.n (padding g m)).map fun (u,v) => positiveEdge u v)
  obtain ⟨order,hbase⟩ := normal_presents c pub prenumber ha hcount pp es
    (padded_presents c rank m hr hm hc f hf hl)
  let E := relabelEdges (Equiv.sumAssoc (Fin (FirstCount c)) I (Fin p)).toEmbedding
    (sumEdges (normalGraph c order) (payloadEdges z n))
  let nn := Equiv.sumCongr (finCongr hcount).symm (Equiv.sumCongr pub (Equiv.refl (Fin p)))
  have heq : q = q' := by dsimp [q,q']; rw [hcount]
  let En := relabelEdges nn.toEmbedding E
  have hfirst : Presents (fun i => (baseAddress ha i).val) En
      (es ++ ((pathPairs a p).map fun (u,v) => positiveEdge u v)) := by
    apply presents_relabel
    exact extend_first c z ha hcount pub order es hbase
  have pay : ∀ k k' : Nat, k = k' →
      ∀ (t : payloadSize z k = payloadSize z k'),
        relabelEdges (finCongr t).toEmbedding (payloadEdges z k) = payloadEdges z k' := by
    intro k k' h t
    subst k'
    ext ⟨u,v⟩
    rw [mem_relabel_equiv]
    rfl
  have eqK : 2*FirstCount c+n = 2*hs.length+n := by rw [hcount]
  let hcast := finCongr heq
  classical
  have rel : ∃ e : Out (FirstCount c) (I ⊕ Fin p) q ≃ Out hs.length (Fin m ⊕ Fin p) q',
      relabelEdges e.toEmbedding (compressedFor E (payloadEdges z (2*FirstCount c+n))) =
        compressedFor En (payloadEdges z (2*hs.length+n)) := by
    obtain ⟨e,he⟩ := relabel_layers hcount.symm (Equiv.sumCongr pub (Equiv.refl (Fin p)))
      E (payloadEdges z (2*FirstCount c+n))
    let left := Equiv.sumCongr (Equiv.refl (Vert hs.length (Fin m ⊕ Fin p))) hcast
    let right := Equiv.sumCongr left (Equiv.refl (Slots hs.length))
    refine ⟨e.trans right,?_⟩
    change relabelEdges (e.toEmbedding.trans right.toEmbedding) _ = _
    rw [← relabel_comp,he]
    change relabelEdges right.toEmbedding (Crown.edges _ (sumEdges (compressedBare En) _)) =
      Crown.edges _ (sumEdges (compressedBare En) _)
    rw [relabel_crown,relabel_disjoint,pay _ _ eqK heq]
    have hr : relabelEdges (Equiv.refl (Vert hs.length (Fin m ⊕ Fin p))).toEmbedding
        (compressedBare En) = compressedBare En := by
      ext ⟨u,v⟩
      rw [mem_relabel_equiv]
      rfl
    rw [hr]
    rfl
  obtain ⟨transport,ht⟩ := rel
  obtain ⟨hn,_,hedges,_⟩ := layout_fields_of_decode hx
  have hN : a+p+hs.length+r+q'+r = x.n := by
    have h := (tail_dimensions g m n z).1
    exact h.symm.trans hn.symm
  let address := (tailAddress (p := p) (q := q') ha).trans (finCongr hN)
  refine ⟨order,transport.trans address,?_⟩
  change Presents ((fun i => (address i).val) ∘ transport) (compressedFor E _) _
  apply (presents_withNumber transport _ _ (fun i => (address i).val)).mp
  rw [ht,hedges]
  have H := present_tail_layers ha (es ++ ((pathPairs a p).map fun (u,v) => positiveEdge u v)) z n En hfirst
  have len : 3*(actualRects (ids (a+p) hs.length) hs (publicIds m ++ ids a p)).length = r := by
    simp [r,guardCount]
  change Presents (fun i => (tailAddress (p := p) (q := q') ha i).val)
      (compressedFor En (payloadEdges z (2*hs.length+n)))
      (tailFields g m n z).edges.toList
  unfold tailFields
  dsimp only
  rw [List.toList_toArray]
  exact (show Presents (fun i => (tailAddress (p := p) (q := q') ha i).val)
      (compressedFor En (payloadEdges z (2*hs.length+n))) _ from by
    convert H using 2; simp [a,p,guardCount,actualRects,es,Nat.add_comm])

#print axioms decoded_two_crowns

end WidthPaper.ReductionComplete







