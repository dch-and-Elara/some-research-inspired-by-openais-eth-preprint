import TailSource

namespace WidthPaper.FinalTail

open Emitter

theorem dedup_nodup {A : Type} [BEq A] [LawfulBEq A] (xs : List A) :
    xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a as =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,dedup_nodup (as.filter fun b => !b == a)⟩
    simp
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem tail_edge_count {g : RawLayout} {p n : Nat} {z : Bool} {x : PathInstance}
    (hx : (tailFields g p n z).toInstance = some x) :
    x.clauses.length ≤ (2*x.n)^2 := by
  obtain ⟨_,_,he,_⟩ := layout_fields_of_decode hx
  have hn : (x.clauses.map rawPair).Nodup := by
    rw [he]
    unfold tailFields
    dsimp only
    rw [List.toList_toArray]
    unfold orderedEdges
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (dedup_nodup _)
  have hh := (List.Nodup.of_map rawPair hn).length_le_card
  have hc : Fintype.card (Literal x.n) = 2*x.n := by
    let e : Literal x.n ≃ Fin x.n × Bool :=
      ⟨fun l => (l.index,l.sign),fun p => ⟨p.1,p.2⟩,by intro l; cases l; rfl,by intro p; cases p; rfl⟩
    rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]
  rwa [Fintype.card_prod,hc,← pow_two] at hh

theorem payloadSize_le (z : Bool) (k : Nat) : payloadSize z k ≤ 3*k+1 := by
  cases z <;> simp [payloadSize]

theorem guardCount_le (m : Nat) : guardCount m ≤ 3+6*m := by
  have h : Nat.clog 2 m ≤ m :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (by decide : 1 < 2)).le
  unfold guardCount
  omega

theorem tail_numeric_counts {g : RawLayout} {inputs n : Nat} {z : Bool}
    {x : PathInstance} (hx : (tailFields g inputs n z).toInstance = some x)
    {S : Nat} (h₁ : 3*inputs ≤ g.n) (hi : inputs ≤ S) (hn : n ≤ S)
    (hm : helperCount g inputs ≤ S) (hb : g.bags.size ≤ g.n) :
    x.n ≤ 30*S+8 ∧ x.budget ≤ 30*S+8 ∧ x.bags.length ≤ 30*S+8 := by
  obtain ⟨hn',hk',_,hb'⟩ := layout_fields_of_decode hx
  let m := helperCount g inputs
  have hp : payloadSize z n ≤ 3*n+1 := payloadSize_le _ _
  have hp' : payloadSize z (2*m+n) ≤ 3*(2*m+n)+1 := payloadSize_le _ _
  have hr := guardCount_le m
  have hbase : g.n+padding g inputs = m+inputs := by
    have hineq : 3*inputs ≤ g.n+padding g inputs := h₁.trans (Nat.le_add_right ..)
    have he := helperIds_length (inputs := inputs) hineq
    change m = _ at he
    omega
  obtain ⟨htn,htk⟩ := tail_dimensions g inputs n z
  have htl := tail_bag_count g inputs n z
  have hbl : x.bags.length = (tailFields g inputs n z).bags.size := by
    simpa only [List.length_map,Array.length_toList] using congrArg List.length hb'
  rw [hbl,hn',hk',htn,htk,htl]
  change g.n+padding g inputs+payloadSize z n+m+guardCount m+payloadSize z (2*m+n)+guardCount m ≤ _ ∧
    2*m+n+2*guardCount m ≤ _ ∧
    g.bags.size+padding g inputs+payloadSize z n+m+payloadSize z (2*m+n) ≤ _
  change m ≤ S at hm
  omega

def wordBound (N : Nat) : Nat :=
  let W := 4*N^2+N
  (4+5*W+W^2)*(2*(W+1)+1)

theorem tail_serializer_cost {g : RawLayout} {inputs n : Nat} {z : Bool} {x : PathInstance}
    (hx : (tailFields g inputs n z).toInstance = some x)
    {S : Nat} (h₁ : 3*inputs ≤ g.n) (hi : inputs ≤ S) (hn : n ≤ S)
    (hm : helperCount g inputs ≤ S) (hb : g.bags.size ≤ g.n) :
    let N := 30*S+8
    x.word.length ≤ wordBound N ∧ ∃ t ≤ 6*wordBound N+2,
      (Program.primitive serializer).Runs (fieldsWire (rawFields (tailFields g inputs n z))) t x.word := by
  let N := 30*S+8
  let W := 4*N^2+N
  obtain ⟨ha,hk,hbs⟩ := tail_numeric_counts hx h₁ hi hn hm hb
  have hW : N ≤ W := Nat.le_add_left .. 
  have he : x.clauses.length ≤ W := by
    have hm := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 ha) 2
    calc
      _ ≤ (2*x.n)^2 := tail_edge_count hx
      _ ≤ (2*N)^2 := hm
      _ ≤ W := by unfold W; rw [Nat.mul_pow]; omega
  have hb' (b : List (Fin x.n)) (hmem : b ∈ x.bags) : b.length ≤ W := by
    obtain ⟨_,_,_,hback⟩ := layout_fields_of_decode hx
    have ha' : b.map Fin.val ∈ (tailFields g inputs n z).bags.toList := by
      rw [← hback]
      exact List.mem_map.mpr ⟨b,hmem,rfl⟩
    unfold tailFields at ha'
    dsimp only at ha'
    rw [List.toList_toArray] at ha'
    obtain ⟨c,hc,he⟩ := List.mem_map.mp ha'
    have hnod : b.Nodup := List.Nodup.of_map Fin.val (he ▸
      (List.mergeSort_perm _ _).nodup_iff.mpr (dedup_nodup _))
    exact (hnod.length_le_card.trans (by simpa only [Fintype.card_fin] using ha)).trans hW
  have hlen := FinalEmitter.poly_words_of_counts x W (ha.trans hW) (hk.trans hW) he (hbs.trans hW) hb'
  have hlog : Nat.log 2 W ≤ W := Nat.log_le_self _ _
  have hword : x.word.length ≤ wordBound N := hlen.trans
    (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨t,ht,hr⟩ := path_serializer x
  rw [(decoded_word hx).2] at hr
  exact ⟨hword,t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hword) 2),hr⟩

open CNFTrace CNFCompiler FinalEmitter

private theorem checked_schedule_cost {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ i, rank i < m)
    (hc : Fintype.card I = m) {B : Nat} (hB : NetLive c rank B)
    {s : SAT3} {z : Bool} {n S : Nat}
    (h : positiveInput s z = .nontrivial n (numberSchedule rank m (c.result,c.table)))
    (hS : FirstCount c ≤ S) (hmS : m ≤ S) (hnS : n ≤ S) :
    ∃ x, emitFunctional s z false = some x ∧
      x.width ≤ 3*B+3+2*guardCount (FirstCount c)-1 ∧
      x.word.length ≤ wordBound (30*S+8) ∧
      ∃ t ≤ 6*wordBound (30*S+8)+2, (Program.primitive serializer).Runs (pathWire x) t x.word := by
  obtain ⟨f,x,hlen,hp,hx,_,hw⟩ := functional_checked_schedule c rank m hr hm hc hB h
  exact by
    let g := rawLayoutOf (triangleInstance f 0)
    have hdec : (tailFields g m n z).toInstance = some x := by
      simpa [emitFunctional,hp] using hx
    have hm' : helperCount g m ≤ S := (prefix_helper_count c rank m hr hm hc f hlen).le.trans hS
    have hn' : 3*m ≤ g.n := by change 3*m ≤ 3*(m+c.table.length+f.length); omega
    have hbags : g.bags.size ≤ g.n := by
      change ((triangleInstance f 0).bags.map (List.map Fin.val)).toArray.size ≤ _
      rw [List.size_toArray,List.length_map,(triangle_bag_size f 0).1]
      change f.length+(m+c.table.length) ≤ 3*(m+c.table.length+f.length)
      omega
    obtain ⟨hw',t,ht,hrun⟩ := tail_serializer_cost hdec hn' hmS hnS hm' hbags
    rw [← (decoded_word hdec).2] at hrun
    exact ⟨x,hx,hw,hw',t,ht,hrun⟩

/-- A polynomial in the original SAT word length bounds the actual
output and its last primitive-stack stage in both nontrivial targets. -/
theorem encoded_final_serializer (s : SAT3) (z : Bool) (h : live (CanonicalTrace.source s)) :
    let L := s.word.length
    let S := 2000*(L+2)^3
    let U := wordBound (30*S+8)
    ∃ x, emitFunctional (CanonicalTrace.prune s) z false = some x ∧
      CanonicalTrace.emitWord s.word z false =
        (if (checkPath x && checkPositive x) = true then some x.word else none) ∧
      x.word.length ≤ U ∧ ∃ t ≤ 6*U+2, (Program.primitive serializer).Runs (pathWire x) t x.word := by
  dsimp only
  let L := s.word.length
  let p := CanonicalTrace.source s
  let S := 2000*(L+2)^3
  have hn : p.n ≤ 3*L := CanonicalTrace.source_bit_bound s
  have hq : addressWidth p ≤ L :=
    (CanonicalTrace.address_bit_bound s).trans
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (by decide : 1 < 2)).le)
  have hL : L+2 ≤ (L+2)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 1 ≤ L+2 by omega) (show 1 ≤ 3 by decide)
  have hs : 2*p.n+addressWidth p+1 ≤ S := by dsimp [S]; omega
  have hs' : p.n ≤ S := by omega
  obtain ⟨h₁,h₀⟩ := canonical_helper_bound s h
  have hfinal : ∃ x, emitFunctional (CanonicalTrace.prune s) z false = some x ∧
      x.word.length ≤ wordBound (30*S+8) ∧
      ∃ t ≤ 6*wordBound (30*S+8)+2, (Program.primitive serializer).Runs (pathWire x) t x.word := by
    cases z
    · obtain ⟨x,hx,_,hw,rt⟩ := checked_schedule_cost (OneChecked p h) publicRankOne
        (2*p.n+addressWidth p) publicRankOne_injective publicRankOne_bound (publicCardOne ..)
        (one_checked_live p h) (CanonicalTrace.actual_positive_inputs s h).1
        h₁ (by omega : 2*p.n+addressWidth p ≤ S) hs'
      exact ⟨x,hx,hw,rt⟩
    · obtain ⟨x,hx,_,hw,rt⟩ := checked_schedule_cost (ZeroChecked p h) publicRankZero
        (2*p.n+addressWidth p+1) publicRankZero_injective publicRankZero_bound (publicCardZero ..)
        (zero_checked_live p h) (CanonicalTrace.actual_positive_inputs s h).2 h₀ hs hs'
      exact ⟨x,hx,hw,rt⟩
  obtain ⟨x,hx,hw,rt⟩ := hfinal
  refine ⟨x,hx,?_,hw,rt⟩
  rw [CanonicalTrace.emitWord_encoded,checked_of_functional hx]
  split <;> rfl

#print axioms encoded_final_serializer
#print axioms tail_edge_count
#print axioms tail_numeric_counts
#print axioms tail_serializer_cost

end WidthPaper.FinalTail
