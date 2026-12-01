import FixedWitness

namespace WidthPaper

/-- Contents of a stack, placed to the right of a two-way tape head.
Blank is distinct from both possible stored bits. -/
def stackOffset (w : Word) (i : Int) : Option Bool :=
  if 0 ≤ i then w[i.toNat]? else none

structure StackTape where
  head : Int
  tape : Int → Option Bool

def StackTape.Represents (s : StackTape) (w : Word) : Prop :=
  ∀ i, s.tape (s.head+i) = stackOffset w i

def StackTape.apply (op : StackOp) (s : StackTape) : StackTape :=
  match op with
  | .keep => s
  | .push b => ⟨s.head-1,Function.update s.tape (s.head-1) (some b)⟩
  | .pop =>
    if s.tape s.head = none then s
    else ⟨s.head+1,Function.update s.tape s.head none⟩

theorem StackTape.top {s : StackTape} {w : Word} (h : s.Represents w) :
    s.tape s.head = w.head? := by
  simpa [stackOffset,List.head?_eq_getElem?] using h 0

theorem StackTape.represents_push {s : StackTape} {w : Word} (h : s.Represents w) (b : Bool) :
    (StackTape.apply (.push b) s).Represents (b :: w) := by
  intro i
  change Function.update s.tape (s.head-1) (some b) (s.head-1+i) = stackOffset (b::w) i
  rcases lt_trichotomy i 0 with hneg | rfl | hpos
  · rw [Function.update_of_ne (by omega)]
    have he : s.head-1+i = s.head+(i-1) := by omega
    rw [he,h]
    simp only [stackOffset,if_neg (show ¬0 ≤ i-1 by omega),if_neg (not_le_of_gt hneg)]
  · rw [Int.add_zero,Function.update_self]
    rfl
  · rw [Function.update_of_ne (by omega)]
    have he : s.head-1+i = s.head+(i-1) := by omega
    rw [he,h]
    have hp : 0 ≤ i-1 := by omega
    have hp' : 0 ≤ i := by omega
    have hn : i.toNat = (i-1).toNat + 1 := by omega
    simp only [stackOffset,if_pos hp,if_pos hp']
    rw [hn]
    rfl

theorem StackTape.represents_pop {s : StackTape} {w : Word} (h : s.Represents w) :
    (StackTape.apply .pop s).Represents w.tail := by
  cases w with
  | nil =>
    simp [StackTape.apply,StackTape.top h]
    exact h
  | cons b w =>
    have htop : s.tape s.head = some b := StackTape.top h
    simp only [StackTape.apply,htop,reduceCtorEq,if_false,List.tail_cons]
    intro i
    change Function.update s.tape s.head none (s.head+1+i) = stackOffset w i
    by_cases hi : 0 ≤ i
    · rw [Function.update_of_ne (by omega)]
      have he : s.head+1+i = s.head+(i+1) := by omega
      rw [he,h]
      have hi' : 0 ≤ i+1 := by omega
      have hn : (i+1).toNat = i.toNat + 1 := by omega
      simp only [stackOffset,if_pos hi,if_pos hi']
      rw [hn,List.getElem?_cons_succ]
    · by_cases hl : i = -1
      · subst i
        have he : s.head+1+(-1) = s.head := by omega
        rw [he,Function.update_self]
        rfl
      · rw [Function.update_of_ne (by omega)]
        have he : s.head+1+i = s.head+(i+1) := by omega
        rw [he,h]
        simp only [stackOffset,if_neg hi,if_neg (show ¬0 ≤ i+1 by omega)]

theorem StackTape.represents_apply {s : StackTape} {w : Word} (h : s.Represents w)
    (op : StackOp) : (StackTape.apply op s).Represents (op.apply w) := by
  cases op with
  | keep => exact h
  | pop => exact StackTape.represents_pop h
  | push b => exact StackTape.represents_push h b

/-- Two bits distinguish blank and the two symbols. -/
def tapeSymbol (value : Option Bool) : Bool × Bool :=
  (value.getD false,value.isSome)

def readSymbol (bits : Bool × Bool) : Option Bool :=
  if bits.2 then some bits.1 else none

theorem readSymbol_tapeSymbol (v : Option Bool) : readSymbol (tapeSymbol v) = v := by
  cases v <;> simp [readSymbol,tapeSymbol]

end WidthPaper
