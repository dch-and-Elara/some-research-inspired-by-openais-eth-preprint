import ReadTwoSemantics

namespace WidthPaper

open scoped BigOperators

/-- Explicit raw clauses, with no supplied decomposition. Literal occurrences
are counted before deleting repetitions or dropping tautologies. -/
structure Raw2CNF where
  n : Nat
  clauses : List (List (Literal n))
  budget : Nat
  arity : ∀ c ∈ clauses, c.length ≤ 2

def Raw2CNF.word (x : Raw2CNF) : Word :=
  natWord x.n ++ natWord x.budget ++ listWord (listWord literalWord) x.clauses

def readRaw2CNF : Reader Raw2CNF := fun w => do
  let (n,rest) ← readNat w
  let (k,rest) ← readNat rest
  let (cs,tail) ← readList (readList (readLiteral n)) rest
  if h : cs.all (fun c => decide (c.length ≤ 2)) = true then
    some (⟨n,cs,k,fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)⟩,tail)
  else none

theorem readRaw2CNF_encoded (x : Raw2CNF) (tail : Word) :
    readRaw2CNF (x.word ++ tail) = some (x,tail) := by
  have hcl := readList_encoded (readLiteral x.n) literalWord readLiteral_encoded
  have hcs := readList_encoded _ _ hcl x.clauses tail
  simp only [readRaw2CNF,Raw2CNF.word,List.append_assoc,readNat_encoded]
  simp [readNat_encoded,hcs]
  exact x.arity

def Raw2CNF.ReadTwo (x : Raw2CNF) : Prop :=
  ∀ i : Fin x.n, (x.clauses.flatMap (List.map Literal.index)).count i ≤ 2

def Raw2CNF.eval (x : Raw2CNF) (a : Fin x.n → Bool) : Bool :=
  x.clauses.all (fun c => c.any (fun l => l.eval a))

noncomputable def Raw2CNF.derivative (x : Raw2CNF) (s : Finset (Fin x.n))
    (a : Fin x.n → Bool) : ZMod 2 :=
  ∑ b : Fin x.n → Bool, if (∀ i ∉ s, b i = a i) ∧ x.eval b = true then 1 else 0

def Raw2CNF.yes (x : Raw2CNF) (target : ZMod 2) : Prop :=
  ∃ s : Finset (Fin x.n), s.Nonempty ∧ s.card ≤ x.budget ∧
    ∀ a, x.derivative s a = target

def RawReadTwoLanguage (target : ZMod 2) (w : Word) : Prop :=
  ∃ x : Raw2CNF, x.word = w ∧ x.ReadTwo ∧ x.yes target

theorem Raw2CNF.word_injective : Function.Injective Raw2CNF.word := by
  intro s t h
  have hs := readRaw2CNF_encoded s []
  have ht := readRaw2CNF_encoded t []
  rw [h,ht] at hs
  exact congrArg Prod.fst (Option.some.inj hs.symm)

theorem raw_read_two_language_encoded (x : Raw2CNF) (target : ZMod 2) :
    RawReadTwoLanguage target x.word ↔ x.ReadTwo ∧ x.yes target := by
  constructor
  · rintro ⟨t,ht,h⟩
    exact Raw2CNF.word_injective ht ▸ h
  · exact fun h => ⟨x,rfl,h⟩

theorem Raw2CNF.eval_empty_clause (x : Raw2CNF) (h : [] ∈ x.clauses)
    (a : Fin x.n → Bool) : x.eval a = false := by
  cases ha : x.eval a
  · rfl
  · have := List.all_eq_true.mp ha [] h
    simp at this

theorem Raw2CNF.derivative_empty_clause (x : Raw2CNF) (h : [] ∈ x.clauses)
    (s : Finset (Fin x.n)) (a : Fin x.n → Bool) : x.derivative s a = 0 := by
  classical
  simp [Raw2CNF.derivative,x.eval_empty_clause h]

theorem Raw2CNF.yes_zero_empty_clause (x : Raw2CNF) (h : [] ∈ x.clauses) :
    x.yes 0 ↔ 0 < x.n ∧ 0 < x.budget := by
  classical
  constructor
  · rintro ⟨s,⟨i,hi⟩,hk,_⟩
    exact ⟨i.pos, (Finset.card_pos.mpr ⟨i,hi⟩).trans_le hk⟩
  · rintro ⟨hn,hk⟩
    exact ⟨{⟨0,hn⟩},Finset.singleton_nonempty _,by simpa using hk,
      fun a => x.derivative_empty_clause h _ a⟩

theorem Raw2CNF.no_one_empty_clause (x : Raw2CNF) (h : [] ∈ x.clauses) : ¬ x.yes 1 := by
  rintro ⟨s,_,_,hs⟩
  have hz := x.derivative_empty_clause h s (fun _ => false)
  exact zero_ne_one (hz.symm.trans (hs _))


def Raw2CNF.Unused (x : Raw2CNF) (i : Fin x.n) : Prop :=
  ∀ clause ∈ x.clauses, ∀ l ∈ clause, l.index ≠ i

/-- Summing any unused coordinate cancels the two completions in every
fibre. This works with binary variable counts without enumerating the
unused coordinates. -/
theorem Raw2CNF.derivative_unused (x : Raw2CNF) {i : Fin x.n}
    (h : x.Unused i) {s : Finset (Fin x.n)} (hi : i ∈ s)
    (a : Fin x.n → Bool) : x.derivative s a = 0 := by
  classical
  let flip (b : Fin x.n → Bool) : Fin x.n → Bool := Function.update b i (!b i)
  have eval_same (b : Fin x.n → Bool) : x.eval (flip b) = x.eval b := by
    apply Bool.eq_iff_iff.mpr
    simp only [Raw2CNF.eval,List.all_eq_true,List.any_eq_true]
    constructor
    · intro hb c hc
      obtain ⟨l,hl,he⟩ := hb c hc
      exact ⟨l,hl,by simpa [Literal.eval,flip,h c hc l hl] using he⟩
    · intro hb c hc
      obtain ⟨l,hl,he⟩ := hb c hc
      exact ⟨l,hl,by simpa [Literal.eval,flip,h c hc l hl] using he⟩
  let f (b : Fin x.n → Bool) : ZMod 2 :=
    if (∀ j ∉ s, b j = a j) ∧ x.eval b = true then 1 else 0
  change ∑ b : Fin x.n → Bool, f b = 0
  apply Finset.sum_ninvolution flip
  · intro b
    have hboundary : (∀ j ∉ s, flip b j = a j) ↔ (∀ j ∉ s, b j = a j) := by
      have hneq (j) (hj : j ∉ s) : j ≠ i := fun he => hj (he.symm ▸ hi)
      exact ⟨fun hf j hj => by simpa [flip,hneq j hj] using hf j hj,
        fun hf j hj => by simpa [flip,hneq j hj] using hf j hj⟩
    have hvalue : f (flip b) = f b := by simp [f,hboundary,eval_same]
    rw [hvalue]
    unfold f
    split
    · decide
    · rfl
  · intro b _ he
    have hb := congrFun he i
    cases hbi : b i <;> simp [flip,hbi] at hb
  · intro b
    exact Finset.mem_univ _
  · intro b
    funext j
    by_cases hj : j = i <;> simp [flip,hj]

theorem Raw2CNF.yes_zero_unused (x : Raw2CNF) {i : Fin x.n}
    (h : x.Unused i) (hk : 0 < x.budget) : x.yes 0 := by
  classical
  exact ⟨{i},Finset.singleton_nonempty _,by simpa using hk,
    fun a => x.derivative_unused h (by simp) a⟩

theorem Raw2CNF.one_certificate_avoids_unused (x : Raw2CNF) {i : Fin x.n}
    (h : x.Unused i) {s : Finset (Fin x.n)} (hs : ∀ a, x.derivative s a = 1) :
    i ∉ s := by
  intro hi
  exact zero_ne_one ((x.derivative_unused h hi (fun _ => false)).symm.trans (hs _))

end WidthPaper
