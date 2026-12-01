import AddressSlotOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

theorem rankedValue_inj : Function.Injective rankedValue := by
  intro a b h
  rcases a with ⟨p,x⟩
  rcases b with ⟨q,y⟩
  cases p <;> cases q <;> simp only [rankedValue,signedOrdinal,Bool.false_eq_true,if_false,if_true] at h
  all_goals first | (exfalso; omega) | congr; omega

/-- A present literal starts with 1, followed by its sign. Negative codes
have a unary zero run and positive codes a unary one run. The opposite
bit terminates the run. A 0 at a literal boundary ends the clause. -/
def literalKeyBits (l : RankedLiteral) : Word :=
  true :: l.1 :: (List.replicate l.2 l.1 ++ [!l.1])

def rowKeyBits (c : List RankedLiteral) : Word :=
  c.flatMap literalKeyBits ++ [false]

def wordLT : Word → Word → Bool
  | [], [] => false
  | [], _::_ => true
  | _::_, [] => false
  | a::xs,b::ys => if a == b then wordLT xs ys else !a && b

def rankedRowLT : List RankedLiteral → List RankedLiteral → Bool
  | [], [] => false
  | [], _::_ => true
  | _::_, [] => false
  | a::xs,b::ys => if a = b then rankedRowLT xs ys else decide (rankedValue a < rankedValue b)

private theorem unaryWordCompare (p : Bool) (i j : Nat) (u v : Word) :
    wordLT (List.replicate i p ++ (!p)::u) (List.replicate j p ++ (!p)::v) =
      (if i = j then wordLT u v else if p then decide (i < j) else decide (j < i)) := by
  induction i generalizing j with
  | zero =>
    cases j <;> cases p <;> simp [wordLT,List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => cases p <;> simp [wordLT,List.replicate_succ]
    | succ j => simpa only [List.replicate_succ,List.cons_append,wordLT,beq_self_eq_true,if_true,
        Nat.succ.injEq,Nat.succ_lt_succ_iff] using ih j

private theorem literalWordCompare (a b : RankedLiteral) (u v : Word) :
    wordLT (literalKeyBits a ++ u) (literalKeyBits b ++ v) =
      (if a = b then wordLT u v else decide (rankedValue a < rankedValue b)) := by
  rcases a with ⟨p,i⟩
  rcases b with ⟨q,j⟩
  cases p <;> cases q
  · rw [show wordLT (literalKeyBits (false,i) ++ u) (literalKeyBits (false,j) ++ v) =
        wordLT (List.replicate i false ++ true::u) (List.replicate j false ++ true::v) by
        simp only [literalKeyBits,wordLT,List.cons_append,List.append_assoc,List.nil_append,
          beq_self_eq_true,if_true,Bool.not_false]]
    have same := unaryWordCompare false i j u v
    simp only [Bool.not_false,Bool.false_eq_true,if_false] at same
    rw [same]
    simp only [Prod.mk.injEq,true_and]
    split
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,rankedValue,signedOrdinal,Bool.false_eq_true,if_false]
      omega
  · have hp : rankedValue (false,i) < rankedValue (true,j) := by
      simp only [rankedValue,signedOrdinal,Bool.false_eq_true,if_false,if_true]
      omega
    simp [literalKeyBits,wordLT,hp]
  · have hp : ¬ rankedValue (true,i) < rankedValue (false,j) := by
      simp only [rankedValue,signedOrdinal,Bool.false_eq_true,if_false,if_true]
      omega
    simp [literalKeyBits,wordLT,hp]
  · rw [show wordLT (literalKeyBits (true,i) ++ u) (literalKeyBits (true,j) ++ v) =
        wordLT (List.replicate i true ++ false::u) (List.replicate j true ++ false::v) by
        simp only [literalKeyBits,wordLT,List.cons_append,List.append_assoc,List.nil_append,
          beq_self_eq_true,if_true,Bool.not_true]]
    have same := unaryWordCompare true i j u v
    simp only [Bool.not_true,if_true] at same
    rw [same]
    simp only [Prod.mk.injEq,true_and]
    split
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,rankedValue,signedOrdinal,if_true]
      omega

theorem rowKeyBits_order (c d : List RankedLiteral) (h : c ≠ d) (u v : Word) :
    wordLT (rowKeyBits c ++ u) (rowKeyBits d ++ v) = rankedRowLT c d := by
  induction c generalizing d with
  | nil =>
    cases d with
    | nil => exact (h rfl).elim
    | cons b bs => rfl
  | cons a as ih =>
    cases d with
    | nil => rfl
    | cons b bs =>
      simp only [rowKeyBits,List.flatMap_cons,List.append_assoc]
      rw [literalWordCompare]
      by_cases e : a = b
      · subst b
        simpa only [rowKeyBits,List.append_assoc,if_pos rfl,rankedRowLT,if_true] using ih bs (fun eq => h (congrArg (a::·) eq))
      · simp only [rankedRowLT,if_neg e]

theorem wordLT_readDigits (a b : Word) (size : a.length = b.length) :
    wordLT a b = decide (readDigits 0 a < readDigits 0 b) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [wordLT,readDigits]
  | cons i a ih =>
    cases b with
    | nil => simp at size
    | cons j b =>
      have eq : a.length = b.length := by simpa using size
      rw [StackCanonical.readDigits_cons,StackCanonical.readDigits_cons,eq]
      have l := StackCanonical.readDigits_lt a
      have r := StackCanonical.readDigits_lt b
      rw [eq] at l
      cases i <;> cases j
      · simpa [wordLT,bitNat] using ih b eq
      · simp [wordLT,bitNat]
        omega
      · simp [wordLT,bitNat]
        omega
      · simpa [wordLT,bitNat] using ih b eq

/-- One leading 1 makes every key canonical binary. The remaining
length is fixed by the table, not by the highest declared sparse ID. -/
def paddedRowKey (width : Nat) (c : List RankedLiteral) : Word :=
  true :: (rowKeyBits c ++ List.replicate (width-(rowKeyBits c).length) false)

def rowKeyNumber (width : Nat) (c : List RankedLiteral) : Nat :=
  readDigits 0 (paddedRowKey width c)

theorem rowKeyNumber_payload (width : Nat) (c : List RankedLiteral) :
    StackHeader.payload (rowKeyNumber width c) = paddedRowKey width c :=
  ((StackCanonical.canonical_payload_iff _).mp rfl).symm

theorem paddedRowKey_len (width : Nat) (c : List RankedLiteral) (h : (rowKeyBits c).length ≤ width) :
    (paddedRowKey width c).length = width+1 := by
  simp only [paddedRowKey,List.length_cons,List.length_append,List.length_replicate]
  omega

theorem rowKeyNumber_order (width : Nat) (c d : List RankedLiteral)
    (hc : (rowKeyBits c).length ≤ width) (hd : (rowKeyBits d).length ≤ width) :
    decide (rowKeyNumber width c < rowKeyNumber width d) = rankedRowLT c d := by
  by_cases e : c = d
  · subst d
    have self (c : List RankedLiteral) : rankedRowLT c c = false := by
      induction c with
      | nil => rfl
      | cons a as ih => simpa only [rankedRowLT,if_pos rfl] using ih
    simp only [Nat.lt_irrefl,decide_false,self]
  · rw [rowKeyNumber,rowKeyNumber,← wordLT_readDigits _ _
      ((paddedRowKey_len width c hc).trans (paddedRowKey_len width d hd).symm)]
    change wordLT (rowKeyBits c ++ _) (rowKeyBits d ++ _) = rankedRowLT c d
    exact rowKeyBits_order c d e _ _

#print axioms rowKeyNumber_payload
#print axioms rowKeyNumber_order

end WidthPaper.ReductionComplete.Normalize

