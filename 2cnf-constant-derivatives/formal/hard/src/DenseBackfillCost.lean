import DenseRankSlots
import DenseRowsFromSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

private theorem length_embed {A : Type} (f : A → Word) (xs : List A) (x : A) (h : x ∈ xs) :
    (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at h
  | cons a tail ih =>
    simp only [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl | found
    · omega
    · have s := ih found
      omega

theorem raw_payload_bound (s : SAT3) (c : List (Literal s.n)) (hc : c ∈ s.clauses)
    (l : Literal s.n) (hl : l ∈ c) :
    (StackHeader.payload l.index.val).length ≤ s.word.length := by
  have one := length_embed literalWord c l hl
  have two := length_embed (listWord literalWord) s.clauses c hc
  simp only [listWord,List.length_append] at two
  simp only [literalWord,natWord,List.length_cons,List.length_append] at one
  simp only [SAT3.word,listWord,List.length_append,StackHeader.payload]
  omega

theorem rankRow_size (s : SAT3) :
    let L := s.word.length
    (DenseTable.rowWire (DenseRank.sparseKeys s) 0).length ≤ 24*L*L+6*L := by
  dsimp only
  let L := s.word.length
  let keys := DenseRank.sparseKeys s
  obtain ⟨size,cap⟩ := DenseRank.sparseKeys_fit s
  have key (ks : List Word) (h : ∀ q ∈ ks, q.length ≤ L) :
      (DenseTable.keyWire ks).length ≤ ks.length*(2*L+1) := by
    induction ks with
    | nil => simp [DenseTable.keyWire]
    | cons a ks ih =>
      have x := h a (by simp)
      have y := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      change (ks.flatMap StackLookup.field).length ≤ ks.length*(2*L+1) at y
      simp only [DenseTable.keyWire,List.flatMap_cons,List.length_append,field_length,
        List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have wire := DenseTable.rowWire_bound keys 0 (3*L) (by simpa only [Nat.zero_add] using size)
  have keyBound := (key keys cap).trans (Nat.mul_le_mul_right (2*L+1) size)
  have r := Nat.mul_le_mul_left (2*(3*L)+1) size
  have eq : (3*L)*(2*L+1)+(2*(3*L)+1)*(3*L) = 24*L*L+6*L := by ring
  change (DenseTable.rowWire keys 0).length ≤ 24*L*L+6*L
  rw [← eq]
  exact wire.trans (Nat.add_le_add keyBound r)

def slotBudget (L : Nat) : Nat :=
  28*(9*(24*L*L+6*L)+31*L+36)+33*L+43

theorem slotTime_bound (s : SAT3) (c : List (Literal s.n)) (hc : c ∈ s.clauses)
    (l : Literal s.n) (hl : l ∈ c) :
    slotTime s l ≤ slotBudget s.word.length := by
  let L := s.word.length
  let keys := DenseRank.sparseKeys s
  let p := CanonicalTrace.prune s
  have raw := raw_payload_bound s c hc l hl
  have rows := rankRow_size s
  have bound : (Emitter.usedIDs p).length ≤ 3*L := by
    have n := (DenseRank.sparseKeys_fit s).1
    simpa only [DenseRank.sparseKeys,List.length_map] using n
  have idx : (Emitter.usedIDs p).idxOf l.index ≤ 3*L :=
    (List.idxOf_le_length).trans bound
  unfold slotTime slotBudget
  change 28*(9*(DenseTable.rowWire keys 0).length+25*(StackHeader.payload l.index.val).length+
      2*(Emitter.usedIDs p).idxOf l.index+36)+33*(StackHeader.payload l.index.val).length+43 ≤
    28*(9*(24*L*L+6*L)+31*L+36)+33*L+43
  change (DenseTable.rowWire keys 0).length ≤ 24*L*L+6*L at rows
  omega

#print axioms rankRow_size
#print axioms slotTime_bound

end WidthPaper.ReductionComplete.Normalize

