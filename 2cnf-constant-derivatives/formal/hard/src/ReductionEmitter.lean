import ReductionTailCover
import ReductionPositive
import TailCost
import SignedWord
import ReductionParser

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter FinalTail

def widthBound (input : Word) : Nat := 173+39*(Nat.log 2 (input.length+2)+1)

theorem functional_from_fixed {s : SAT3} {z b : Bool}
    (h : positiveInput s z = .fixed b) :
    emitFunctional s z false = some (fixedInstance z b) := by
  unfold emitFunctional emitPositive
  rw [h]
  cases z <;> cases b <;> rfl

theorem fixed_input_decision {s : SAT3} {z b : Bool}
    (h : positiveInput (CanonicalTrace.prune s) z = .fixed b) :
    (fixedInstance z b).yes (if z then 0 else 1) ↔ SAT3Language s.word := by
  apply FinalEmitter.canonical_easy_yes
  let p := CanonicalTrace.source s
  change (if [] ∈ CNFTrace.normalized p then PositiveInput.fixed false else
    if h : 1 < (CNFTrace.normalized p).length then
      PositiveInput.nontrivial p.n (scheduledNet p z (Nat.zero_lt_of_lt h))
    else PositiveInput.fixed true) = _ at h
  by_cases he : [] ∈ CNFTrace.normalized p
  · simp [he] at h
    subst b
    simp [FinalEmitter.easyCase,p,he]
  · by_cases hn : 1 < (CNFTrace.normalized p).length
    · simp [he,hn] at h
    · simp [he,hn] at h
      subst b
      change (if [] ∈ CNFTrace.normalized p then some false else
        if (CNFTrace.normalized p).length ≤ 1 then some true else none) = _
      simp [he,show (CNFTrace.normalized p).length ≤ 1 by omega]

theorem fixed_input_when_not_live (s : SAT3) (z : Bool)
    (h : ¬ CNFTrace.live (CanonicalTrace.source s)) :
    ∃ b, positiveInput (CanonicalTrace.prune s) z = .fixed b := by
  let p := CanonicalTrace.source s
  change ∃ b, (if [] ∈ CNFTrace.normalized p then PositiveInput.fixed false else
    if h : 1 < (CNFTrace.normalized p).length then
      PositiveInput.nontrivial p.n (scheduledNet p z (Nat.zero_lt_of_lt h))
    else PositiveInput.fixed true) = _
  by_cases he : [] ∈ CNFTrace.normalized p
  · exact ⟨false,if_pos he⟩
  · have hn : ¬ 1 < (CNFTrace.normalized p).length := fun h' => h ⟨he,h'⟩
    exact ⟨true,by rw [if_neg he,dif_neg hn]⟩

open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter in
theorem nontrivial_checker {s : SAT3} {z : Bool} {n : Nat} {net : ScheduledNet}
    (h : positiveInput s z = .nontrivial n net)
    (f : WireCNF (net.inputs+net.gates.size))
    (hf : WidthPaper.Emitter.finiteGraph (net.inputs+net.gates.size)
      (FinalEmitter.scheduledRawRows net) = some f) :
    ∃ x, emitFunctional s z false = some x ∧ checkedEmitter s z false = some x ∧
      x.clauses ≠ [] := by
  obtain ⟨hg,x,hx,_,_⟩ := functional_tail h hf
  let p := triangleInstance f 0
  let g := rawLayoutOf p
  let q := tailFields g net.inputs n z
  have hd : q.toInstance = some x := by
    simpa only [emitFunctional,hg,Option.bind_some,if_false] using hx
  have hb := raw_of_instance_bounded p
  have hn : 3*net.inputs ≤ g.n := by change 3*net.inputs ≤ 3*(net.inputs+net.gates.size+f.length); omega
  have hv := decoded_valid hd (tail_covers g net.inputs n z (rawLayoutOf_covers p (triangle_valid _ _)) hb hn)
  have sh := triangle_shape f 0
  obtain ⟨hp,hu⟩ := decoded_positive hd (tail_positive g net.inputs n z (raw_positive sh.1 sh.2) hn)
  have hne : x.clauses ≠ [] := by
    obtain ⟨_,_,hw,_⟩ := layout_fields_of_decode hd
    intro he
    rw [he,List.map_nil] at hw
    let a := g.n+padding g net.inputs
    let m := (helperIds a net.inputs).length
    let start := a+payloadSize z n+m
    let marks := ids (a+payloadSize z n) m
    let pr := (marks,publicIds net.inputs ++ ids a (payloadSize z n))
    let rest := bitRects marks (helperIds a net.inputs) (List.range (Nat.clog 2 m))
    have hm : positiveEdge start (start+1) ∈ rectWrite start (pr::rest) := by
      simp [rectWrite,rectEdges]
    have mem : positiveEdge start (start+1) ∈ q.edges.toList := by
      change positiveEdge start (start+1) ∈ orderedEdges
        (g.edges.toList ++ _ ++ _ ++ rectWrite start (pr::rest) ++ _ ++ _)
      rw [mem_orderedEdges]
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr hm))
    rw [← hw] at mem
    exact List.not_mem_nil mem
  exact ⟨x,hx,checked_positive_of_valid hx hv hp hu,hne⟩

open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter in
private theorem nontrivial_numberSchedule {I : Type} (rank : I → Nat) (m : Nat)
    (run : CNFTrace.Register I × CNFTrace.Table I) {s : SAT3} {z : Bool} {n : Nat}
    (h : positiveInput s z = .nontrivial n (numberSchedule rank m run))
    (f : WireCNF (m+run.2.length))
    (hf : WidthPaper.Emitter.finiteGraph (m+run.2.length)
      (FinalEmitter.scheduledRawRows (numberSchedule rank m run)) = some f) :
    ∃ x, emitFunctional s z false = some x ∧ checkedEmitter s z false = some x ∧
      x.clauses ≠ [] := by
  let net := numberSchedule rank m run
  have hw : net.inputs+net.gates.size = m+run.2.length := by simp [net,numberSchedule]
  let test (w : Nat) := ∃ f : WireCNF w,
    WidthPaper.Emitter.finiteGraph w (FinalEmitter.scheduledRawRows net) = some f
  have ok : test (m+run.2.length) := ⟨f,hf⟩
  have ⟨f',hf'⟩ : test (net.inputs+net.gates.size) := hw ▸ ok
  exact nontrivial_checker h f' hf'

theorem positive_checked_all (s : SAT3) (z : Bool) :
    ∃ x, checkedEmitter (CanonicalTrace.prune s) z false = some x ∧ x.clauses ≠ [] ∧
      CanonicalTrace.emitWord s.word z false = some x.word ∧
      x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧ x.width ≤ widthBound s.word := by
  have h : ∃ x, checkedEmitter (CanonicalTrace.prune s) z false = some x ∧ x.clauses ≠ [] := by
    by_cases live : CNFTrace.live (CanonicalTrace.source s)
    · cases z
      · obtain ⟨hinput,f,hf,_,_⟩ := FinalEmitter.actual_word_one_triangle s live
        obtain ⟨x,_,hc,hn⟩ := nontrivial_numberSchedule _ _ _ hinput f hf
        exact ⟨x,hc,hn⟩
      · obtain ⟨hinput,f,hf,_,_⟩ := FinalEmitter.actual_word_zero_triangle s live
        obtain ⟨x,_,hc,hn⟩ := nontrivial_numberSchedule _ _ _ hinput f hf
        exact ⟨x,hc,hn⟩
    · obtain ⟨b,hb⟩ := fixed_input_when_not_live s z live
      have hc : checkedEmitter (CanonicalTrace.prune s) z false = some (fixedInstance z b) := by
        exact checked_positive_of_valid (functional_from_fixed hb) (fixed_path z b)
          (fixed_structure z b).1 (fixed_structure z b).2.1
      have hne : (fixedInstance z b).clauses ≠ [] := by cases z <;> cases b <;> decide
      exact ⟨_,hc,hne⟩
  obtain ⟨x,hc,hne⟩ := h
  have he : CanonicalTrace.emitWord s.word z false = some x.word := by
    simp [CanonicalTrace.emitWord_encoded,hc]
  obtain ⟨hv,hu,hp⟩ := checkedEmitter_sound hc
  have hw : x.width ≤ widthBound s.word := by
    by_cases live : CNFTrace.live (CanonicalTrace.source s)
    · obtain ⟨y,hy,hw⟩ := unchecked_encoded_width s z live
      have eq : x = y := Option.some.inj ((checked_positive_functional hc).symm.trans hy)
      exact eq.symm ▸ hw
    · obtain ⟨b,hb⟩ := fixed_input_when_not_live s z live
      have eq : x = fixedInstance z b := Option.some.inj
        ((checked_positive_functional hc).symm.trans (functional_from_fixed hb))
      subst x
      exact (fixed_structure z b).2.2.2.2.trans (by unfold widthBound; omega)
  exact ⟨x,hc,hne,he,hv,hp,hu,hw⟩

#print axioms nontrivial_checker
#print axioms positive_checked_all

end WidthPaper.ReductionComplete




