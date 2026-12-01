import ReadTwoStackFinish
import ReadTwoStackKeys
import ReadTwoWorkBounds

namespace WidthPaper.ReadTwo.StackDP

open AOracleMachineTime (bitsValue)

def digits (width price : Nat) : Word :=
  List.replicate price true ++ List.replicate (width-price) false

@[simp] theorem length_digits {width price : Nat} (h : price ≤ width) :
    (digits width price).length = width := by
  simp only [digits,List.length_append,List.length_replicate]
  omega

private theorem value_false (n : Nat) : bitsValue (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,bitsValue,ih]

private theorem value_ranks (p tail : Nat) :
    bitsValue (List.replicate p true ++ List.replicate tail false)+1 = 2^p := by
  induction p with
  | zero => simp [value_false]
  | succ p ih =>
    simp only [List.replicate_succ,List.cons_append,bitsValue,pow_succ,Bool.toNat_true]
    omega

theorem digits_order (w a b : Nat) : bitsValue (digits w a) ≤ bitsValue (digits w b) ↔ a ≤ b := by
  have ha := value_ranks a (w-a)
  have hb := value_ranks b (w-b)
  change bitsValue (digits w a)+1 = _ at ha
  change bitsValue (digits w b)+1 = _ at hb
  exact (show bitsValue (digits w a) ≤ bitsValue (digits w b) ↔ 2^a ≤ 2^b by omega).trans
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat)))

def valueWord (width budget price : Nat) : Word :=
  pairWord (digits width (min budget width)) (digits width price)

def rows (es : List Event) : Frontier := executableRun es executableInitial

def framed (es : List Event) (target : Bool) (budget : Nat) : Word :=
  StackLookup.inputWord (StackKey.word (executableKey target true))
    ((rows es).map fun (k,price) => (StackKey.word k,valueWord es.length budget price))

private theorem lookup_encoded (xs : Frontier) (key : Key) (f : Nat → Word) :
    StackLookup.lookup (StackKey.word key) (xs.map fun (k,n) => (StackKey.word k,f n)) =
      (xs.find? fun z => decide (z.1 = key)).map (fun z => f z.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,p⟩ := x
    by_cases h : key = k
    · subst k
      simp [StackLookup.lookup]
    · have hk : k ≠ key := Ne.symm h
      have hw : StackKey.word key ≠ StackKey.word k := fun he => h (StackKey.word_injective he)
      simp [StackLookup.lookup, hw, hk, ih]

private theorem found_decision (es : List Event) (target : Bool) (budget : Nat) :
    let xs := rows es
    let k := executableKey target true
    executableAccept es target budget =
      ((xs.find? fun z => decide (z.1 = k)).map fun z => decide (z.2 ≤ budget)).getD false := by
  let xs := rows es
  let k := executableKey target true
  change executableAccept es target budget =
    ((xs.find? fun z => decide (z.1 = k)).map fun z => decide (z.2 ≤ budget)).getD false
  change (xs.any fun z => decide (z.1 = k ∧ z.2 ≤ budget)) = _
  cases he : xs.find? (fun z => decide (z.1 = k)) with
  | none =>
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,decide_eq_true_eq,Option.map_none,Option.getD_none,Bool.false_eq_true,iff_false]
    rintro ⟨z,hz,hk,_⟩
    exact List.find?_eq_none.mp he z hz (decide_eq_true hk)
  | some z =>
    have hmem : z ∈ xs := List.mem_of_find?_eq_some he
    have hk : z.1 = k := of_decide_eq_true (List.find?_some (p := fun z : Key × Nat => decide (z.1 = k)) he)
    have hunts : StackKey.UniquePrices (rows es) := by
      intro key a b ha hb
      exact StackKey.run_unique es executableInitial
        (fun {_ _ _} h₁ h₂ => StackKey.initial_unique h₁ h₂) ha hb
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,decide_eq_true_eq,Option.map_some,Option.getD_some]
    constructor
    · rintro ⟨x,hx,hkey,hprice⟩
      obtain ⟨u,p⟩ := x
      obtain ⟨v,q⟩ := z
      dsimp only [Prod.fst,Prod.snd] at *
      subst u
      subst v
      exact (hunts hx hmem) ▸ hprice
    · intro h
      exact ⟨z,hmem,hk,h⟩

private theorem frontier_bound (es : List Event) : (rows es).length ≤ frontierLimit := by
  have inBound : executableInitial.length ≤ frontierLimit := by
    change 1 ≤ frontierLimit
    unfold frontierLimit
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  have claim (es : List Event) (xs : Frontier) (hxs : xs.length ≤ frontierLimit) :
      (executableRun es xs).length ≤ frontierLimit := by
    induction es generalizing xs with
    | nil => exact hxs
    | cons e es ih => exact ih _ (executableCompress_length _)
  exact claim es executableInitial inBound

theorem framed_length (es : List Event) (target : Bool) (budget : Nat) :
    (framed es target budget).length ≤ 520*(frontierLimit+1)*(es.length+2) := by
  have perEntry (z : Key × Nat) (hz : z ∈ rows es) :
      (StackLookup.record (StackKey.word z.1, valueWord es.length budget z.2)).length =
        518+6*es.length := by
    have hc := StackKey.initial_prices es z hz
    have hm : min budget es.length ≤ es.length := min_le_right _ _
    simp only [StackLookup.record,List.length_append,StackLookup.length_field,StackKey.word_length,
      valueWord,pairWord,List.length_replicate,List.length_singleton,length_digits hc,length_digits hm]
    omega
  have hl (xs : Frontier) (h : ∀ z ∈ xs, z ∈ rows es) :
      (xs.flatMap (fun z => StackLookup.record
        (StackKey.word z.1,valueWord es.length budget z.2))).length ≤ (518+6*es.length)*xs.length := by
    induction xs with
    | nil => simp
    | cons z zs ih =>
      have hp := perEntry z (h z (List.mem_cons_self ..))
      have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  have hh := hl (rows es) (fun _ h => h)
  unfold framed StackLookup.inputWord
  rw [List.length_append,StackLookup.length_field,StackKey.word_length,List.flatMap_map]
  change 2*257+1+_ ≤ _
  have htotal := hh.trans (Nat.mul_le_mul_left _ (frontier_bound es))
  have horizon : 518+6*es.length ≤ 520*(es.length+2) := by omega
  have h := htotal.trans (Nat.mul_le_mul_right frontierLimit horizon)
  have hf : 515 ≤ 520*(es.length+2) := by omega
  calc
    _ ≤ 520*(es.length+2) + 520*(es.length+2)*frontierLimit := Nat.add_le_add hf h
    _ = _ := by ring

/-- The actual physical finishing program performs key lookup, moves the
selected comparison record and compares its price with the capped budget. -/
theorem program_runs (es : List Event) (target : Bool) (budget : Nat) :
    ∃ t ≤ (2000*(frontierLimit+1)+100)*(es.length+2),
      StackFinish.program.Runs (framed es target budget) t [executableAccept es target budget] := by
  let xs := rows es
  let k := executableKey target true
  let f := valueWord es.length budget
  let raw := StackLookup.inputWord (StackKey.word k)
    (xs.map fun z => (StackKey.word z.1,f z.2))
  let found := (xs.find? fun z => decide (z.1 = k)).map fun z => f z.2
  obtain ⟨l,hl,hlookup⟩ := StackLookup.program_runs (StackKey.word k)
    (xs.map fun z => (StackKey.word z.1,f z.2))
  rw [lookup_encoded] at hlookup
  obtain ⟨p,hp,hprep⟩ := StackFinish.prepare_runs found
  have wordBound : raw.length ≤ 520*(frontierLimit+1)*(es.length+2) :=
    framed_length es target budget
  change l ≤ 3*raw.length+4 at hl
  have linTime : l ≤ 3*(520*(frontierLimit+1)*(es.length+2))+4 :=
    hl.trans (by omega)
  have compose (a b : Word) (hwidth : a.length = b.length)
      (hw : a.length ≤ es.length+1)
      (outputLen : (StackLookup.outputWord found).length ≤ 3*es.length+2)
      (hpayload : StackFinish.payload found = pairWord a b)
      (dec : decide (bitsValue b ≤ bitsValue a) = executableAccept es target budget) :
      ∃ t ≤ (2000*(frontierLimit+1)+100)*(es.length+2),
        StackFinish.program.Runs (framed es target budget) t [executableAccept es target budget] := by
    have compare := StackFinish.compare_runs a b hwidth
    rw [dec] at compare
    rw [hpayload] at hprep
    have run := Program.Runs.then (Program.Runs.then hlookup hprep) compare
    refine ⟨(l+1+p)+1+(7*a.length+10),?_,run⟩
    calc
      _ ≤ 3*(520*(frontierLimit+1)*(es.length+2)) + 13*es.length + 36 := by omega
      _ ≤ (2000*(frontierLimit+1)+100)*(es.length+2) := by
        have hh := Nat.mul_le_mul_right (es.length+2)
          (show 3*520*(frontierLimit+1) ≤ 2000*(frontierLimit+1) by omega)
        have hdiff : 13*es.length+36 ≤ 100*(es.length+2) := by omega
        calc
          _ = (3*520*(frontierLimit+1))*(es.length+2) + (13*es.length+36) := by ring
          _ ≤ (2000*(frontierLimit+1))*(es.length+2)+100*(es.length+2) := Nat.add_le_add hh hdiff
          _ = _ := by ring
  have decision := found_decision es target budget
  change executableAccept es target budget =
      ((xs.find? fun z => decide (z.1 = k)).map fun z => decide (z.2 ≤ budget)).getD false at decision
  cases e : xs.find? (fun z => decide (z.1 = k)) with
  | none =>
    have hf : found = none := by simp [found,e]
    apply compose [false] [true] rfl (by simp)
    · simp [hf, StackLookup.outputWord]
    · simp [hf, StackFinish.payload, StackFinish.missing]
    · have hres : executableAccept es target budget = false := by simpa [e] using decision
      rw [hres]
      decide
  | some z =>
    have hz : z ∈ xs := List.mem_of_find?_eq_some e
    have hc := StackKey.initial_prices es z hz
    have hm : min budget es.length ≤ es.length := min_le_right _ _
    have hf : found = some (valueWord es.length budget z.2) := by simp [found,f,e]
    apply compose (digits es.length (min budget es.length)) (digits es.length z.2)
    · rw [length_digits hm,length_digits hc]
    · simp [length_digits hm]
    · simp [hf,StackLookup.outputWord,valueWord,pairWord,List.length_append,length_digits hm,length_digits hc]
      omega
    · simp [hf,StackFinish.payload,valueWord]
    · have hdec : executableAccept es target budget = decide (z.2 ≤ budget) := by simpa [e] using decision
      rw [hdec]
      have eq : bitsValue (digits es.length z.2) ≤ bitsValue (digits es.length (min budget es.length)) ↔
          z.2 ≤ budget := (digits_order _ _ _).trans (by omega)
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using eq

#print axioms program_runs

end WidthPaper.ReadTwo.StackDP

