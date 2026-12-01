import AddressSlotCompare

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

def rankedValue (p : RankedLiteral) : Int := signedOrdinal p.1 p.2

def slotLiteral (c : List RankedLiteral) (i : Fin 3) : Option RankedLiteral := c[i.val]?

def compareOutcome (c : List RankedLiteral) (i j : Fin 3) : Bool :=
  match slotLiteral c i, slotLiteral c j with
  | some l, some r => decide (rankedValue l < rankedValue r)
  | _, _ => false

def slotView (c : List RankedLiteral) (s : Store 12) : Prop :=
  ∀ i, s (signBank i) = ((slotLiteral c i).map Prod.fst).toList ∧
    s (idBank i) = marks ((slotLiteral c i).map Prod.snd |>.getD 0)

private def twoPresent (i j : Fin 3) (v : Tops 12) : Bool :=
  (v (signBank i)).isSome && (v (signBank j)).isSome

def comparePair (i j : Fin 3) : Block 12 :=
  if h : i ≠ j then
    Block.test (twoPresent i j) (compareLoadedSlots i j h) (changeOne 12 (.push false))
  else changeOne 12 (.push false)

theorem comparePair_runs (i j : Fin 3) (s : Store 12) (c : List RankedLiteral)
    (view : slotView c s) (h₁ : s 10 = []) (h₂ : s 11 = []) (U : Nat) (cap : ∀ x ∈ c, x.2 ≤ U) :
    ∃ t ≤ 2*U+16, (comparePair i j).Run s t (put s 12 (compareOutcome c i j :: s 12)) := by
  by_cases ne : i ≠ j
  · have vl := view i
    have vr := view j
    cases il : slotLiteral c i <;> cases jr : slotLiteral c j
    all_goals
      try
        have no : twoPresent i j (tops s) = false := by simp [twoPresent,tops,vl.1,vr.1,il,jr]
        refine ⟨3,by omega,?_⟩
        simp only [comparePair,dif_pos ne,compareOutcome,il,jr]
        exact Block.test_no no (changeOne_run 12 (.push false) s)
    rename_i l r
    have someL : l ∈ c := List.mem_of_getElem? il
    have yes : twoPresent i j (tops s) = true := by simp [twoPresent,tops,vl.1,vr.1,il,jr]
    obtain ⟨t,ht,run⟩ := compareLoadedSlots_runs i j ne s l r
      (by simpa [il] using vl.2) (by simpa [jr] using vr.2)
      (by simpa [il] using vl.1) (by simpa [jr] using vr.1) h₁ h₂
    have mn := (min_le_left l.2 r.2).trans (cap _ someL)
    refine ⟨t+1,by omega,?_⟩
    simp only [comparePair,dif_pos ne,compareOutcome,il,jr,rankedValue]
    exact Block.test_yes yes run
  · have same : i = j := by simpa using ne
    subst j
    have no : compareOutcome c i i = false := by cases e : slotLiteral c i <;> simp [compareOutcome,e]
    rw [no]
    refine ⟨2,by omega,?_⟩
    simpa only [comparePair,dif_neg (not_not_intro rfl),StackOp.apply] using changeOne_run 12 (.push false) s

def comparisonPairs : List (Fin 3 × Fin 3) := [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]

def compareList (pairs : List (Fin 3 × Fin 3)) : Block 12 :=
  pairs.foldr (fun p later => (comparePair p.1 p.2).seq later) Block.skip

theorem compareList_runs (pairs : List (Fin 3 × Fin 3)) (c : List RankedLiteral)
    (s : Store 12) (view : slotView c s) (h₁ : s 10 = []) (h₂ : s 11 = [])
    (U : Nat) (cap : ∀ x ∈ c, x.2 ≤ U) :
    ∃ t ≤ (2*U+16)*pairs.length+1, (compareList pairs).Run s t
      (put s 12 ((pairs.map fun p => compareOutcome c p.1 p.2).reverse ++ s 12)) := by
  induction pairs generalizing s with
  | nil =>
    exact ⟨1,by simp,by simpa only [compareList,List.foldr_nil,List.map_nil,
      List.reverse_nil,List.nil_append,put_same] using Block.skip_run s⟩
  | cons p ps ih =>
    obtain ⟨u,hu,run⟩ := comparePair_runs p.1 p.2 s c view h₁ h₂ U cap
    let m := put s 12 (compareOutcome c p.1 p.2 :: s 12)
    have keep (j : Fin 3) :
        m (signBank j) = s (signBank j) ∧ m (idBank j) = s (idBank j) := by
      fin_cases j <;> exact ⟨rfl,rfl⟩
    have vm : slotView c m := by
      intro j
      rw [(keep j).1,(keep j).2]
      exact view j
    obtain ⟨v,hv,next⟩ := ih m vm h₁ h₂
    refine ⟨u+v,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · simpa only [compareList,List.foldr_cons,List.map_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append,m,put_here,put_again] using Block.seq_run run next

def comparisonFlags (c : List RankedLiteral) : Word :=
  (comparisonPairs.map fun p => compareOutcome c p.1 p.2).reverse

def flagLT (w : Word) (i j : Fin 3) : Bool :=
  w[comparisonPairs.reverse.idxOf (i,j)]?.getD false

theorem flagLT_exact (c : List RankedLiteral) (i j : Fin 3) :
    flagLT (comparisonFlags c) i j = compareOutcome c i j := by
  have self (k : Fin 3) : compareOutcome c k k = false := by
    cases e : slotLiteral c k <;> simp [compareOutcome,e]
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | rw [self]
      change (comparisonFlags c)[6]?.getD false = false
      rw [List.getElem?_eq_none (by simp [comparisonFlags,comparisonPairs])]
      rfl

/-- Consume a fixed prefix of Boolean flags through finite control. The
generated transition table contains a branch for every prefix. -/
def branchFlags (bank : Bank 12) : Nat → (Word → Block 12) → Block 12
  | 0, finish => finish []
  | n+1, finish => Block.test (fun v => v bank == some true)
      ((changeOne bank .pop).seq (branchFlags bank n fun bs => finish (true::bs)))
      ((changeOne bank .pop).seq (branchFlags bank n fun bs => finish (false::bs)))

theorem branchFlags_runs (bank : Bank 12) (bits tail : Word) (s out : Store 12)
    (start : s bank = bits ++ tail) (finish : Word → Block 12) (t : Nat)
    (h : (finish bits).Run (put s bank tail) t out) :
    (branchFlags bank bits.length finish).Run s (3*bits.length+t) out := by
  induction bits generalizing s finish with
  | nil =>
    rw [List.nil_append] at start
    simpa only [branchFlags,List.length_nil,Nat.mul_zero,Nat.zero_add,← start,put_same] using h
  | cons b bs ih =>
    let m := put s bank (bs++tail)
    have pop : (changeOne bank .pop).Run s 2 m := by
      simpa only [m,start,List.cons_append,StackOp.apply,List.tail_cons] using changeOne_run bank .pop s
    have go := ih m (put_here ..) (fun w => finish (b::w))
      (by simpa only [m,put_again] using h)
    have val : (tops s bank == some true) = b := by cases b <;> simp [tops,start]
    have time : 2+(3*bs.length+t)+1 = 3*(b::bs).length+t := by
      simp only [List.length_cons]
      omega
    cases b with
    | false =>
      rw [← time]
      exact Block.test_no val (Block.seq_run pop go)
    | true =>
      rw [← time]
      exact Block.test_yes val (Block.seq_run pop go)

#print axioms comparePair_runs
#print axioms compareList_runs
#print axioms flagLT_exact
#print axioms branchFlags_runs

end WidthPaper.ReductionComplete.Normalize

