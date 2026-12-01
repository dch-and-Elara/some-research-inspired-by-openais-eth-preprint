import Instances

namespace WidthPaper

abbrev Reader (α : Type) := Word → Option (α × Word)

def readPrefixLength : Reader Nat
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (readPrefixLength rest).map (fun (n, tail) => (n+1, tail))

def bitNat (b : Bool) : Nat := if b then 1 else 0

def readDigits (start : Nat) (bits : Word) : Nat :=
  bits.foldl (fun n b => 2*n + bitNat b) start

private theorem digitChar_bit (n : Nat) :
    bitNat (Nat.digitChar (n % 2) == '1') = n % 2 := by
  by_cases h : n % 2 = 0
  · simp [h, Nat.digitChar, bitNat]
  · have h' : n % 2 = 1 := by omega
    simp [h', Nat.digitChar, bitNat]

private theorem toDigitsCore_read (fuel n : Nat) (acc : List Char) (h : n < fuel) :
    readDigits 0 ((Nat.toDigitsCore 2 fuel n acc).map (· == '1')) =
      readDigits n (acc.map (· == '1')) := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ fuel ih =>
    by_cases hq : n / 2 = 0
    · simp only [Nat.toDigitsCore, hq, if_true, List.map_cons, readDigits,
        List.foldl_cons, digitChar_bit]
      have he : 2 * 0 + n % 2 = n := by omega
      rw [he]
    · simp only [Nat.toDigitsCore, hq, if_false]
      rw [ih _ _ (by omega)]
      simp only [List.map_cons, readDigits, List.foldl_cons, digitChar_bit]
      have he : 2 * (n / 2) + n % 2 = n := by omega
      rw [he]

theorem toDigits_read (n : Nat) :
    readDigits 0 ((Nat.toDigits 2 n).map (· == '1')) = n := by
  simpa [Nat.toDigits, readDigits] using toDigitsCore_read (n+1) n [] (Nat.lt_succ_self n)

theorem readPrefixLength_encoded (n : Nat) (tail : Word) :
    readPrefixLength (List.replicate n true ++ false :: tail) = some (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readPrefixLength, ih]

def readNat : Reader Nat := fun word => do
  let (length, rest) ← readPrefixLength word
  if length ≤ rest.length then
    some (readDigits 0 (rest.take length), rest.drop length)
  else none

theorem readNat_encoded (n : Nat) (tail : Word) :
    readNat (natWord n ++ tail) = some (n,tail) := by
  let bits := (Nat.toDigits 2 n).map (· == '1')
  have he : natWord n ++ tail = List.replicate bits.length true ++ false :: (bits ++ tail) := by
    simp [natWord,bits,List.append_assoc]
  rw [he]
  unfold readNat
  rw [readPrefixLength_encoded]
  simp [bits,toDigits_read]

def readLiteral (n : Nat) : Reader (Literal n)
  | [] => none
  | sign :: word => do
    let (idx, tail) ← readNat word
    if h : idx < n then some (⟨⟨idx,h⟩,sign⟩, tail) else none

theorem readLiteral_encoded {n : Nat} (l : Literal n) (tail : Word) :
    readLiteral n (literalWord l ++ tail) = some (l,tail) := by
  cases l with
  | mk v b =>
    simp only [literalWord, List.cons_append, readLiteral, readNat_encoded]
    simp [v.isLt]

def readEntries {α : Type} (read : Reader α) : Nat → Reader (List α)
  | 0, word => some ([], word)
  | n+1, word => do
    let (v,rest) ← read word
    let (vs,tail) ← readEntries read n rest
    some (v :: vs,tail)

def readList {α : Type} (read : Reader α) : Reader (List α) := fun word => do
  let (n,rest) ← readNat word
  readEntries read n rest

private theorem readEntries_encoded {α : Type} (read : Reader α) (encode : α → Word)
    (h : ∀ a tail, read (encode a ++ tail) = some (a,tail)) (vs : List α) (tail : Word) :
    readEntries read vs.length (vs.flatMap encode ++ tail) = some (vs,tail) := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readEntries, h]
    simp [ih]

theorem readList_encoded {α : Type} (read : Reader α) (encode : α → Word)
    (h : ∀ a tail, read (encode a ++ tail) = some (a,tail)) (vs : List α) (tail : Word) :
    readList read (listWord encode vs ++ tail) = some (vs,tail) := by
  simp only [readList, listWord, List.append_assoc, readNat_encoded]
  exact readEntries_encoded read encode h vs tail

def readSAT3 : Reader SAT3 := fun w => do
  let (n,rest) ← readNat w
  let (cs,tail) ← readList (readList (readLiteral n)) rest
  if h : cs.all (fun c => decide (c.length ≤ 3)) = true then
    some (⟨n,cs,fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)⟩,tail)
  else none

theorem readSAT3_encoded (s : SAT3) (tail : Word) :
    readSAT3 (s.word ++ tail) = some (s,tail) := by
  have hcl := readList_encoded (readLiteral s.n) literalWord readLiteral_encoded
  have hcs := readList_encoded _ _ hcl s.clauses tail
  simp only [readSAT3, SAT3.word, List.append_assoc, readNat_encoded]
  simp [hcs]
  exact s.sizeClause

theorem sat3_word_injective : Function.Injective SAT3.word := by
  intro s t h
  have hs := readSAT3_encoded s []
  have ht := readSAT3_encoded t []
  rw [h,ht] at hs
  exact congrArg Prod.fst (Option.some.inj hs.symm)

theorem sat3_language_encoded (s : SAT3) : SAT3Language s.word ↔ s.yes := by
  constructor
  · rintro ⟨t,ht,hy⟩
    exact sat3_word_injective ht ▸ hy
  · exact fun h => ⟨s,rfl,h⟩

end WidthPaper
