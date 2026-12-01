import FinalSigned

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace WidthPaper.SignedLift

private theorem perm_listWord_length {A : Type} (field : A → Word) {xs ys : List A}
    (h : xs.Perm ys) : (listWord field xs).length = (listWord field ys).length := by
  unfold listWord
  simp only [List.length_append,h.length_eq,(h.flatMap_right field).length_eq]

private theorem same_bag_words {n : Nat} {bs es : List (List (Fin n))}
    (h : List.Forall₂ List.Perm bs es) :
    (listWord (listWord (fun v : Fin n => natWord v.val)) bs).length =
      (listWord (listWord (fun v : Fin n => natWord v.val)) es).length := by
  let enc := listWord (fun v : Fin n => natWord v.val)
  have payloads : (bs.flatMap enc).length = (es.flatMap enc).length := by
    induction h with
    | nil => rfl
    | cons first rest ih =>
      simp only [List.flatMap_cons,List.length_append,ih]
      exact congrArg (fun l => l+_) (perm_listWord_length (fun v : Fin n => natWord v.val) first)
  change (listWord enc bs).length = (listWord enc es).length
  simp only [listWord,List.length_append,h.length_eq,payloads]

theorem same_encoded_length {n K K' : Nat} {cs ds : List (Literal n × Literal n)}
    {bs es : List (List (Fin n))} (budget : K=K') (clauses : cs.Perm ds)
    (bags : List.Forall₂ List.Perm bs es) :
    (PathInstance.mk n cs K bs).word.length = (PathInstance.mk n ds K' es).word.length := by
  unfold PathInstance.word
  simp only [List.length_append,budget, same_bag_words bags,
    perm_listWord_length (fun c => literalWord c.1 ++ literalWord c.2) clauses]

/-- Quantitative bit and serializer bounds on the executable word. Here M is
the actual old clause count, and B is determined by the actual old degrees. -/
theorem emitSignedFromBags_meter {N T : Nat}
    (es : List (Fin N × Fin N)) (bags : Fin T → Finset (Fin N))
    (cover : TwoCNFWidth.Covers (fun u v => (u,v) ∈ es) bags)
    (loopless : ∀ (e : Fin N × Fin N), e ∈ es → e.1 ≠ e.2) (nonempty : es ≠ [])
    (g : Nat) (hg : 3 ≤ g) (K q : Nat) (zero : Bool) (width : ∀ t, (bags t).card ≤ q) :
    let x := emitSignedFromBags es bags cover loopless nonempty g K zero
    let B := fixedStride g * maxDegree (ordered es bags cover)
    let U := x.n+x.budget+x.clauses.length+x.bags.length+2*q+1
    let bound := (4+4*(es.length+N*B)+(N*B+N+es.length)*(2*q+2))*(2*(Nat.log 2 U+1)+1)
    x.word.length ≤ bound ∧
    ∃ steps ≤ 6*bound+2, (Program.primitive Emitter.serializer).Runs (Emitter.pathWire x) steps x.word := by
  let old := ordered es bags cover
  let h := ordered_nonempty es bags cover nonempty
  let H := hostsFromOldBags es bags cover loopless
  let x := emitSignedFromBags es bags cover loopless nonempty g K zero
  let y := signedFromBags es bags cover loopless nonempty g K zero
  let B := fixedStride g * maxDegree old
  let U := x.n+x.budget+x.clauses.length+x.bags.length+2*q+1
  let bound := (4+4*(es.length+N*B)+(N*B+N+es.length)*(2*q+2))*(2*(Nat.log 2 U+1)+1)
  have ⟨eqK,eqC,eqB⟩ := emitCompactFields_refines g h H K zero
  have lword : x.word.length=y.word.length := same_encoded_length eqK eqC eqB
  have c : x.clauses.length=y.clauses.length := eqC.length_eq
  have b : x.bags.length=y.bags.length := eqB.length_eq
  have k : x.budget=y.budget := eqK
  have width' : ∀ t, (oldActive H t).card ≤ q := fun t => by
    rw [computed_old_bag es bags cover loopless]
    exact width t
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,size,_⟩ := signedCompactPath_exact g h H hg K q zero width'
  have hlen := (ordered_perm es bags cover).length_eq
  have hB : cycleLast g (ordered es bags cover)+1 = B := fixed_block g h
  rw [hB,hlen] at size
  have size' : y.word.length ≤
      (4+4*(es.length+N*B)+(N*B+N+es.length)*(2*q+2))*
        (2*(Nat.log 2 (y.n+y.budget+y.clauses.length+y.bags.length+2*q+1)+1)+1) := size
  have actual : x.word.length ≤ bound := by
    dsimp only [bound,U]
    rw [lword,k,c,b]
    exact size'
  obtain ⟨t,ht,run⟩ := Emitter.path_serializer x
  exact ⟨actual,t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 actual) 2),run⟩

#print axioms same_encoded_length
#print axioms emitSignedFromBags_meter
end WidthPaper.SignedLift
