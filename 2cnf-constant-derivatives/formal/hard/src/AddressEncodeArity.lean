import AddressChargedLiteral
import AddressClauseSpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

def encodeOrdered (indices : List (Fin 3)) : Block 12 :=
  indices.foldr (fun i rest => (encodeKeySlot i).seq rest) Block.skip

def codedSlots (s : Store 12) (c : List RankedLiteral) (indices : List (Fin 3)) : Store 12 :=
  indices.foldl (fun t i => codedSlot t i (getRanked c i)) s

private theorem other_id (i j : Fin 3) (ne : j ≠ i) : idBank j ≠ idBank i := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private theorem sign_id (i j : Fin 3) : signBank j ≠ idBank i := by
  fin_cases i <;> fin_cases j <;> decide

private theorem afterCode_view (s : Store 12) (i j : Fin 3) (l : RankedLiteral)
    (c : List RankedLiteral) (ne : j ≠ i)
    (h : s (signBank j) = ((slotLiteral c j).map Prod.fst).toList ∧
      s (idBank j) = marks ((slotLiteral c j).map Prod.snd |>.getD 0)) :
    (codedSlot s i l) (signBank j) = ((slotLiteral c j).map Prod.fst).toList ∧
      (codedSlot s i l) (idBank j) = marks ((slotLiteral c j).map Prod.snd |>.getD 0) := by
  have e₁ : signBank j ≠ 7 := by fin_cases j <;> decide
  have e₂ : signBank j ≠ 10 := by fin_cases j <;> decide
  have e₃ : idBank j ≠ 7 := by fin_cases j <;> decide
  have e₄ : idBank j ≠ 10 := by fin_cases j <;> decide
  simpa only [codedSlot,put_other _ e₁,put_other _ e₂,put_other _ e₃,put_other _ e₄,
    put_other _ (sign_id i j),put_other _ (other_id i j ne)] using h

theorem encodeOrdered_runs (s : Store 12) (c : List RankedLiteral) (indices : List (Fin 3))
    (h : indices.Nodup)
    (view : ∀ j ∈ indices, s (signBank j) = ((slotLiteral c j).map Prod.fst).toList ∧
      s (idBank j) = marks ((slotLiteral c j).map Prod.snd |>.getD 0))
    (taken : ∀ j ∈ indices, slotLiteral c j = some (getRanked c j)) (U : Nat)
    (cap : ∀ l ∈ c, l.2 ≤ U) :
    ∃ t ≤ (3*U+8)*indices.length+1,
      (encodeOrdered indices).Run s t (codedSlots s c indices) := by
  induction indices generalizing s with
  | nil => exact ⟨1,by simp,Block.skip_run _⟩
  | cons i is ih =>
    obtain ⟨notSeen,nd⟩ := List.nodup_cons.mp h
    obtain ⟨sign,id⟩ := view i List.mem_cons_self
    have entry := taken i List.mem_cons_self
    rw [entry] at id sign
    let next := codedSlot s i (getRanked c i)
    have first := encodeKeySlot_runs s i _ id sign
    have keep (j : Fin 3) (hj : j ∈ is) := afterCode_view s i j (getRanked c i) c
      (fun eq => notSeen (eq ▸ hj)) (view j (List.mem_cons_of_mem _ hj))
    obtain ⟨u,hu,h₂⟩ := ih next nd keep (fun j hj => taken j (List.mem_cons_of_mem _ hj))
    have fit := cap _ (List.mem_of_getElem? entry)
    refine ⟨3*(getRanked c i).2+8+u,?_,Block.seq_run first h₂⟩
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem codedSlots_view (s : Store 12) (c : List RankedLiteral) (is : List (Fin 3))
    (outside : Bank 12) (other₇ : outside ≠ 7) (other₁₀ : outside ≠ 10)
    (other : ∀ i ∈ is, outside ≠ idBank i) :
    let w := (is.map (getRanked c)).flatMap literalKeyBits
    let t := codedSlots s c is
    t 7 = w.reverse++s 7 ∧ t 10 = (s 10).drop w.length ∧ t outside = s outside := by
  dsimp only
  induction is generalizing s with
  | nil => simp [codedSlots]
  | cons i rest ih =>
    let m := codedSlot s i (getRanked c i)
    have s₇ : m 7 = (literalKeyBits (getRanked c i)).reverse ++ s 7 := put_here ..
    have s₁₀ : m 10 = (s 10).drop (literalKeyBits (getRanked c i)).length := rfl
    have sx : m outside = s outside := by
      unfold m codedSlot
      rw [put_other _ other₇,put_other _ other₁₀,put_other _ (other _ List.mem_cons_self)]
    obtain ⟨a,b,d⟩ := ih m (fun j hj => other j (List.mem_cons_of_mem _ hj))
    change codedSlots m c rest 7 = _ ∧ codedSlots m c rest 10 = _ ∧ codedSlots m c rest outside = _
    simp only [List.map_cons,List.flatMap_cons,List.reverse_append,List.append_assoc,List.length_append]
    refine ⟨?_,?_,d.trans sx⟩
    · simpa only [s₇,List.append_assoc] using a
    · simpa only [s₁₀,List.drop_drop] using b

def encodeByArity : Block 12 :=
  Block.test high (Block.test low (encodeOrdered [0,1,2]) (encodeOrdered [0,1]))
    (Block.test low (encodeOrdered [0]) (encodeOrdered []))

private theorem exactSlots (n : Nat) (h : n ≤ 3) :
    liveIndices n = if n = 0 then [] else if n = 1 then [0] else if n = 2 then [0,1] else [0,1,2] := by
  have ways : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases ways with rfl | rfl | rfl | rfl <;> rfl

theorem encodeByArity_runs (s : Store 12) (c : List RankedLiteral) (n : c.length ≤ 3)
    (view : slotView c s) (h₂ : s 2 = [c.length % 2 == 1])
    (out : Word) (h₁₃ : s 13 = (c.length / 2 == 1)::out)
    (U : Nat) (cap : ∀ l ∈ c, l.2 ≤ U) :
    ∃ t ≤ 9*U+27, encodeByArity.Run s t (codedSlots s c (liveIndices c.length)) := by
  have d : (liveIndices c.length).Nodup := by
    have ways : c.length = 0 ∨ c.length = 1 ∨ c.length = 2 ∨ c.length = 3 := by omega
    rcases ways with e | e | e | e <;> rw [e] <;> decide
  obtain ⟨t,ht,run⟩ := encodeOrdered_runs s c (liveIndices c.length) d
    (fun j _ => view j) (fun i hi => liveIndices_present c n i hi) U cap
  have small : low (tops s) = (c.length % 2 == 1) := by simp [low,tops,h₂]
  have large : high (tops s) = (c.length / 2 == 1) := by simp [high,tops,h₁₃]
  have fit : (liveIndices c.length).length ≤ 3 := (by simp [liveIndices])
  have w := Nat.mul_le_mul_left (3*U+8) fit
  refine ⟨t+1+1,by omega,?_⟩
  have ar : c.length = 0 ∨ c.length = 1 ∨ c.length = 2 ∨ c.length = 3 := by omega
  rcases ar with e | e | e | e
  all_goals rw [e] at run small large ⊢
  · exact Block.test_no large (Block.test_no small run)
  · exact Block.test_no large (Block.test_yes small run)
  · exact Block.test_yes large (Block.test_no small run)
  · exact Block.test_yes large (Block.test_yes small run)

#print axioms encodeOrdered_runs
#print axioms codedSlots_view
#print axioms encodeByArity_runs

end WidthPaper.ReductionComplete.Normalize

