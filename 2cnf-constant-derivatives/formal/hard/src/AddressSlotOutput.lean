import AddressSlotOrder
import DensePhysicalCopy

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire

private def writeSlotSign (i : Fin 3) : Block 12 :=
  Block.atom fun v j => if j = 13 then .push ((v (signBank i)).getD false) else .keep

private theorem writeSlotSign_runs (i : Fin 3) (s : Store 12) (b : Bool)
    (h : s (signBank i) = [b]) :
    (writeSlotSign i).Run s 2 (put s 13 (b::s 13)) := by
  have run := Block.atom_run (k:=12)
    (fun v j => if j = 13 then .push ((v (signBank i)).getD false) else .keep) s
  have e : update (fun j => if j = 13 then .push ((tops s (signBank i)).getD false) else .keep) s =
      put s 13 (b::s 13) := by
    funext j
    by_cases eq : j = 13 <;> simp [update,tops,h,put,eq,StackOp.apply]
  exact e ▸ run

def writeSortedSlot (i : Fin 3) : Block 12 :=
  (writeSlotSign i).seq
    ((copyForward (idBank i) 7 11).seq
      (emitKeyAt 7 13 2 (by decide) (by decide) (by decide)))

theorem writeSortedSlot_runs (i : Fin 3) (s : Store 12) (l : RankedLiteral)
    (x : s (idBank i) = marks l.2) (sg : s (signBank i) = [l.1])
    (z₇ : s 7 = []) (z₁₁ : s 11 = []) :
    (writeSortedSlot i).Run s (8*l.2+6) (put s 13 ((rankedLitWord l).reverse ++ s 13)) := by
  let s₁ := put s 13 (l.1::s 13)
  let s₂ := put s₁ 7 (marks l.2)
  have fst := writeSlotSign_runs i s l.1 sg
  have snd := copyForward_runs (idBank i) 7 11 (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by decide) s₁ z₁₁
  have q : s₁ (idBank i) = marks l.2 := by
    fin_cases i <;> exact x
  have h₇ : s₁ 7 = [] := z₇
  rw [q,h₇,List.append_nil,marks_len] at snd
  have thr := emitKeyAt_runs 7 13 2 (by decide) (by decide) (by decide) s₂
  have e₇ : s₂ 7 = marks l.2 := put_here ..
  have e₁₃ : s₂ 13 = l.1::s 13 := rfl
  rw [e₇,e₁₃,marks_len] at thr
  have fin : put (put s₂ 7 []) 13 ((StackLookup.field (marks l.2)).reverse ++ l.1::s 13) =
      put s 13 ((rankedLitWord l).reverse ++ s 13) := by
    have h : put s₂ 7 [] = s₁ := by
      change put (put s₁ 7 (marks l.2)) 7 [] = s₁
      rw [put_again,← h₇,put_same]
    rw [h]
    simp only [s₁,put_again,rankedLitWord,signedRankField,List.reverse_cons,List.append_assoc,
      List.singleton_append]
  rw [fin] at thr
  have run := Block.seq_run fst (Block.seq_run snd thr)
  have time : 2+(6*l.2+2+(2*l.2+2)) = 8*l.2+6 := by omega
  rwa [time] at run

def writeSortedSlots (is : List (Fin 3)) : Block 12 :=
  is.foldr (fun i rest => (writeSortedSlot i).seq rest) Block.skip

theorem writeSortedSlots_runs (is : List (Fin 3)) (s : Store 12) (c : List RankedLiteral)
    (view : slotView c s) (z₇ : s 7 = []) (z₁₁ : s 11 = [])
    (take : ∀ i ∈ is, (slotLiteral c i).isSome = true) (U : Nat)
    (cap : ∀ l ∈ c, l.2 ≤ U) :
    ∃ t ≤ (8*U+6)*is.length+1, (writeSortedSlots is).Run s t
      (put s 13 (((is.filterMap (slotLiteral c)).flatMap rankedLitWord).reverse ++ s 13)) := by
  induction is generalizing s with
  | nil =>
    exact ⟨1,by simp,by simpa only [writeSortedSlots,List.foldr_nil,List.filterMap_nil,
      List.flatMap_nil,List.reverse_nil,List.nil_append,put_same] using Block.skip_run s⟩
  | cons i rest ih =>
    have live := take i List.mem_cons_self
    cases e : slotLiteral c i with
    | none => simp [e] at live
    | some l =>
      obtain ⟨sign,id⟩ := view i
      rw [e] at sign id
      have read := writeSortedSlot_runs i s l id sign z₇ z₁₁
      let m := put s 13 ((rankedLitWord l).reverse ++ s 13)
      have view' : slotView c m := by
        intro j
        fin_cases j <;> exact view _
      have keep (j) (hj : j ∈ rest) := take j (List.mem_cons_of_mem _ hj)
      obtain ⟨u,hu,next⟩ := ih m view' z₇ z₁₁ keep
      have bound := cap l (List.mem_of_getElem? e)
      refine ⟨8*l.2+6+u,?_,?_⟩
      · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
        omega
      · simpa only [writeSortedSlots,List.foldr_cons,List.filterMap_cons,e,List.flatMap_cons,
          List.reverse_append,List.append_assoc,m,put_here,put_again] using Block.seq_run read next

def emitSorted (is : List (Fin 3)) : Block 12 :=
  (changeOne 13 (.push (is.length % 2 == 1))).seq
    ((changeOne 13 (.push (is.length / 2 == 1))).seq (writeSortedSlots is))

theorem emitSorted_runs (is : List (Fin 3)) (s : Store 12) (c : List RankedLiteral)
    (view : slotView c s) (z₇ : s 7 = []) (z₁₁ : s 11 = [])
    (take : ∀ i ∈ is, (slotLiteral c i).isSome = true) (U : Nat)
    (cap : ∀ l ∈ c, l.2 ≤ U) :
    ∃ t ≤ (8*U+6)*is.length+5, (emitSorted is).Run s t
      (put s 13 (((is.filterMap (slotLiteral c)).flatMap rankedLitWord).reverse ++
        (DenseInput.arityBits is.length).reverse ++ s 13)) := by
  let m := put s 13 ((is.length % 2 == 1)::s 13)
  let n := put m 13 ((is.length / 2 == 1)::m 13)
  have view' : slotView c n := by
    intro j
    fin_cases j <;> exact view _
  obtain ⟨u,hu,run⟩ := writeSortedSlots_runs is n c view' z₇ z₁₁ take U cap
  have first := changeOne_run 13 (.push (is.length % 2 == 1)) s
  have second := changeOne_run 13 (.push (is.length / 2 == 1)) m
  refine ⟨2+(2+u),by omega,?_⟩
  have joined := Block.seq_run first (Block.seq_run second run)
  simpa only [m,n,StackOp.apply,put_here,put_again,DenseInput.arityBits,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.append_assoc] using joined

#print axioms writeSortedSlot_runs
#print axioms emitSorted_runs

end WidthPaper.ReductionComplete.Normalize

