import StackTape

namespace WidthPaper

/-- The symbols on the two sides of one ordinary tape head. Each finite
list extends with blanks beyond its end. -/
structure TapeZipper where
  left : List (Bool × Bool)
  right : List (Bool × Bool)

abbrev TapeSymbol := Bool × Bool

def blankSymbol : TapeSymbol := (false,false)

def readSide (xs : List TapeSymbol) (i : Nat) : TapeSymbol :=
  xs[i]?.getD blankSymbol

@[simp] theorem readSide_cons_zero (x : TapeSymbol) (xs : List TapeSymbol) :
    readSide (x::xs) 0 = x := rfl

@[simp] theorem readSide_cons_succ (x : TapeSymbol) (xs : List TapeSymbol) (i : Nat) :
    readSide (x::xs) (i+1) = readSide xs i := rfl

theorem readSide_tail (xs : List TapeSymbol) (i : Nat) :
    readSide xs.tail i = readSide xs (i+1) := by
  cases xs <;> rfl

def TapeZipper.read (z : TapeZipper) (i : Int) : TapeSymbol :=
  if 0 ≤ i then readSide z.right i.toNat else readSide z.left (-i-1).toNat

def TapeZipper.write (z : TapeZipper) (b : TapeSymbol) : TapeZipper :=
  ⟨z.left,b :: z.right.tail⟩

def TapeZipper.moveRight (z : TapeZipper) : TapeZipper :=
  ⟨readSide z.right 0 :: z.left,z.right.tail⟩

def TapeZipper.moveLeft (z : TapeZipper) : TapeZipper :=
  ⟨z.left.tail,readSide z.left 0 :: z.right⟩

theorem TapeZipper.read_write (z : TapeZipper) (b : TapeSymbol) (i : Int) :
    (z.write b).read i = if i = 0 then b else z.read i := by
  rcases lt_trichotomy i 0 with hneg | rfl | hpos
  · simp only [TapeZipper.read,TapeZipper.write,if_neg (not_le_of_gt hneg),
      if_neg (ne_of_lt hneg)]
  · rfl
  · have hp : 0 ≤ i := hpos.le
    have hn : i.toNat = (i-1).toNat+1 := by omega
    simp only [TapeZipper.read,TapeZipper.write,if_pos hp,if_neg (ne_of_gt hpos)]
    rw [hn,readSide_cons_succ,readSide_tail]

theorem TapeZipper.read_moveRight (z : TapeZipper) (i : Int) :
    z.moveRight.read i = z.read (i+1) := by
  by_cases h : 0 ≤ i
  · have h' : 0 ≤ i+1 := by omega
    have hn : (i+1).toNat = i.toNat + 1 := by omega
    simp only [TapeZipper.read,TapeZipper.moveRight,if_pos h,if_pos h']
    rw [hn,readSide_tail]
  · by_cases h1 : i = -1
    · subst i
      rfl
    · have h' : ¬0 ≤ i+1 := by omega
      have hn : (-i-1).toNat = (-(i+1)-1).toNat+1 := by omega
      simp only [TapeZipper.read,TapeZipper.moveRight,if_neg h,if_neg h']
      rw [hn,readSide_cons_succ]

theorem TapeZipper.read_moveLeft (z : TapeZipper) (i : Int) :
    z.moveLeft.read i = z.read (i-1) := by
  by_cases h : 0 ≤ i
  · by_cases h0 : i = 0
    · subst i
      rfl
    · have h' : 0 ≤ i-1 := by omega
      have hn : i.toNat = (i-1).toNat+1 := by omega
      simp only [TapeZipper.read,TapeZipper.moveLeft,if_pos h,if_pos h']
      rw [hn,readSide_cons_succ]
  · have h' : ¬0 ≤ i-1 := by omega
    have hn : (-(i-1)-1).toNat = (-i-1).toNat+1 := by omega
    simp only [TapeZipper.read,TapeZipper.moveLeft,if_neg h,if_neg h']
    rw [hn,readSide_tail]

def encodeSymbols (symbols : List TapeSymbol) : Word :=
  symbols.flatMap fun b => [b.1,b.2]

theorem encodeSymbols_push (symbol : TapeSymbol) (xs : List TapeSymbol) :
    encodeSymbols (symbol :: xs) =
      (StackOp.push symbol.1).apply ((StackOp.push symbol.2).apply (encodeSymbols xs)) := rfl

theorem encodeSymbols_pop (xs : List TapeSymbol) :
    encodeSymbols xs.tail =
      StackOp.pop.apply (StackOp.pop.apply (encodeSymbols xs)) := by
  cases xs <;> rfl

end WidthPaper
