import ReductionBaseGraph

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Finset CNFTrace CNFCompiler CrownCompose Emitter FinalTail FinalEmitter

noncomputable def beforeOuterAddress {a m p q : Nat} (h : 3*m ≤ a) :
    Vert (helperIds a m).length (Fin m ⊕ Fin p) ⊕ Fin q ≃
      Fin (a+p+(helperIds a m).length+guardCount (helperIds a m).length+q) :=
  (Equiv.sumCongr (firstAddress h) (Equiv.refl (Fin q))).trans finSumFinEquiv

theorem present_tail_layers {a m : Nat} (h : 3*m ≤ a)
    (raw : List RawEdge) (z : Bool) (n : Nat)
    (E : Finset (InnerOld (helperIds a m).length (Fin m ⊕ Fin (payloadSize z n)) ×
      InnerOld (helperIds a m).length (Fin m ⊕ Fin (payloadSize z n))))
    (he : Presents (fun i => (baseAddress h i).val) E raw) :
    let hs := helperIds a m
    let r := guardCount hs.length
    let p := payloadSize z n
    let q := payloadSize z (2*hs.length+n)
    let start := a+p+hs.length
    let second := start+r
    let top := second+q
    let rects := actualRects (ids (a+p) hs.length) hs (publicIds m ++ ids a p)
    Presents (fun i => (tailAddress (p := p) (q := q) h i).val)
      (compressedFor E (payloadEdges z (2*hs.length+n)))
      (orderedEdges (raw ++ rectWrite start rects ++
        ((pathPairs second q).map fun (u,v) => positiveEdge u v) ++ outerEdges start top r)) := by
  dsimp only
  let hs := helperIds a m
  let r := guardCount hs.length
  let p := payloadSize z n
  let q := payloadSize z (2*hs.length+n)
  let start := a+p+hs.length
  let second := start+r
  let top := second+q
  let rects := actualRects (ids (a+p) hs.length) hs (publicIds m ++ ids a p)
  let e := firstAddress (p := p) h
  let emb : InnerOld hs.length (Fin m ⊕ Fin p) ↪ Vert hs.length (Fin m ⊕ Fin p) :=
    Function.Embedding.inr.trans Function.Embedding.inl
  have hbase : Presents (fun i => (e i).val) (relabelEdges emb E) raw := by
    apply presents_embedding
    exact he
  have hrect : Presents (fun i => (e i).val) firstGadget (rectWrite start rects) := gadget_presents h
  have hc : Presents (fun i => (e i).val) (compressedBare E) (raw ++ rectWrite start rects) := by
    rw [compressedBare_eq]
    convert (presents_union hbase hrect) using 1
    ext ⟨u,v⟩
    simp only [mem_union]
    rfl
  have hj := presents_join hc (payload_presents second z (2*hs.length+n))
  let old := beforeOuterAddress (p := p) (q := q) h
  classical
  let mate := oldHelper (W := Fin q) (bareHelper : Slots hs.length ↪ Vert hs.length (Fin m ⊕ Fin p))
  have hm (i : Slots hs.length) : (old (mate i)).val = start+(slotNumber _ i).val := rfl
  have f_eq : Sum.elim (fun i => (e i).val) (fun i => second+i.val) =
      (fun i => (old i).val) := by
    funext i
    cases i <;> rfl
  rw [f_eq] at hj
  have hop := presents_crown old (slotNumber hs.length) mate start hm _ _ hj
  have f_eq' : Sum.elim (fun i => (old i).val) (fun i => top+(slotNumber hs.length i).val) =
      (fun i => (tailAddress (p := p) (q := q) h i).val) := by
    funext i
    cases i <;> rfl
  change Presents (Sum.elim (fun i => (old i).val) (fun i => top+(slotNumber hs.length i).val)) _ _ at hop
  rw [f_eq'] at hop
  intro b
  rw [mem_orderedEdges]
  exact hop b

#print axioms present_tail_layers

end WidthPaper.ReductionComplete








