import ScheduleBagHit
import AddressRankReader

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

open private WidthPaper.ReductionComplete.Normalize.readArity from DenseNormalizeClause

def rowHits (i : Nat) (ls : List (Nat × Bool)) : Bool :=
  ls.any (fun l => l.1 == i)

private def scanHitLiterals (n : Nat) : Block 12 :=
  (List.replicate n ()).foldr (fun _ next => scanHitLiteral.seq next) Block.skip

private theorem scanHitLiterals_runs (ls : List (Nat × Bool)) (tail : Word) (i M : Nat) (seen : Bool)
    (bound : ∀ l ∈ ls, l.1 ≤ M) (needle : i ≤ M) :
    ∃ t ≤ (12*M+50)*ls.length+1,
      (scanHitLiterals ls.length).Run (hitStore (ls.flatMap numericLiteralWire++tail) i seen) t
        (hitStore tail i (seen || rowHits i ls)) := by
  induction ls generalizing seen with
  | nil =>
    simp only [scanHitLiterals,List.length_nil,List.replicate_zero,List.foldr_nil,Nat.mul_zero,
      Nat.zero_add,List.flatMap_nil,List.nil_append,rowHits,List.any_nil,Bool.or_false]
    exact ⟨1,le_rfl,Block.skip_run _⟩
  | cons l ls ih =>
    obtain ⟨u,hu,A⟩ := scanHitLiteral_runs l (ls.flatMap numericLiteralWire++tail) i seen
    obtain ⟨v,hv,B⟩ := ih (seen || (l.1 == i)) (fun x hx => bound x (List.mem_cons_of_mem _ hx))
    have p := bound l List.mem_cons_self
    have q := Nat.min_le_right l.1 i
    refine ⟨u+v,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · simpa only [scanHitLiterals,List.length_cons,List.replicate_succ,List.foldr_cons,
        List.flatMap_cons,List.append_assoc,rowHits,List.any_cons,Bool.or_assoc] using Block.seq_run A B

private def hitForArity (k : Nat) : Block 12 :=
  (changeOne 2 .pop).seq ((changeOne 13 .pop).seq (scanHitLiterals k))

private def hitSmall : Block 12 := Block.test low (hitForArity 1) (hitForArity 0)
private def hitLarge : Block 12 := Block.test low (hitForArity 3) (hitForArity 2)
private def hitSelect : Block 12 := Block.test high hitLarge hitSmall

/-- Read a truth row, disregarding signs, and remember whether the selected
wire occurs in the row. A one-bit accumulator allows repeated literals. -/
def scanHitRow : Block 12 := (WidthPaper.ReductionComplete.Normalize.readArity).seq hitSelect

theorem scanHitRow_runs (ls : List (Nat × Bool)) (tail : Word) (i M : Nat) (seen : Bool)
    (short : ls.length ≤ 3) (bound : ∀ l ∈ ls, l.1 ≤ M) (needle : i ≤ M) :
    ∃ t ≤ 36*M+162,
      scanHitRow.Run (hitStore (numericRowWire ls++tail) i seen) t
        (hitStore tail i (seen || rowHits i ls)) := by
  let wire := ls.flatMap numericLiteralWire++tail
  let s := hitStore (numericRowWire ls++tail) i seen
  let a := afterHeader s ls.length wire
  let result := hitStore tail i (seen || rowHits i ls)
  have A := readArity_runs s ls.length wire (by
    change numericRowWire ls++tail = DenseInput.arityBits ls.length++wire
    simp only [numericRowWire,wire,List.append_assoc])
  have C := changeOne_run (2 : Bank 12) .pop a
  let b := put a 2 []
  have C' : (changeOne 2 .pop).Run a 2 b := C
  have D := changeOne_run (13 : Bank 12) .pop b
  have d : put b 13 (StackOp.apply .pop (b 13)) = hitStore wire i seen := by
    funext j
    fin_cases j <;> rfl
  rw [d] at D
  obtain ⟨u,hu,E⟩ := scanHitLiterals_runs ls tail i M seen bound needle
  have F : (hitForArity ls.length).Run a (2+(2+u)) result := Block.seq_run C' (Block.seq_run D E)
  have arities : ls.length = 0 ∨ ls.length = 1 ∨ ls.length = 2 ∨ ls.length = 3 := by omega
  have H : hitSelect.Run a (2+(2+u)+1+1) result := by
    have lo : low (tops a) = (ls.length%2 == 1) := by simp [a,afterHeader,low,tops,put]
    have hi : high (tops a) = (ls.length/2 == 1) := by simp [a,afterHeader,high,tops]
    rcases arities with h | h | h | h
    all_goals rw [h] at F lo hi
    · exact Block.test_no (cond := high) (yes := hitLarge) hi
        (Block.test_no (cond := low) (yes := hitForArity 1) lo F)
    · exact Block.test_no (cond := high) (yes := hitLarge) hi
        (Block.test_yes (cond := low) (no := hitForArity 0) lo F)
    · exact Block.test_yes (cond := high) (no := hitSmall) hi
        (Block.test_no (cond := low) (yes := hitForArity 3) lo F)
    · exact Block.test_yes (cond := high) (no := hitSmall) hi
        (Block.test_yes (cond := low) (no := hitForArity 2) lo F)
  have ub := Nat.mul_le_mul_left (12*M+50) short
  rw [show (12*M+50)*3 = 36*M+150 by omega] at ub
  exact ⟨_,by omega,Block.seq_run A H⟩

def scanHitRows : Block 12 := Block.loop (nonempty 0) scanHitRow

theorem scanHitRows_runs (F : Emitter.RawCNF) (i M : Nat) (seen : Bool)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (bound : ∀ row ∈ F, ∀ l ∈ row, l.1 ≤ M) (needle : i ≤ M) :
    ∃ t ≤ (36*M+163)*F.length+1,
      scanHitRows.Run (hitStore (numericCNFWire F) i seen) t
        (hitStore [] i (seen || F.any (rowHits i))) := by
  induction F generalizing seen with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,numericCNFWire,List.flatMap_nil,
      List.any_nil,Bool.or_false]
    exact ⟨1,le_rfl,Block.loop_done rfl⟩
  | cons row F ih =>
    obtain ⟨u,hu,A⟩ := scanHitRow_runs row (numericCNFWire F) i M seen
      (short row List.mem_cons_self) (bound row List.mem_cons_self) needle
    obtain ⟨v,hv,B⟩ := ih (seen || rowHits i row)
      (fun r hr => short r (List.mem_cons_of_mem _ hr))
      (fun r hr => bound r (List.mem_cons_of_mem _ hr))
    have nz : nonempty 0 (tops (hitStore (numericRowWire row++numericCNFWire F) i seen)) = true := rfl
    have exec := Block.loop_step nz A B
    refine ⟨u+v+1,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · simpa only [scanHitRows,numericCNFWire,List.flatMap_cons,List.any_cons,Bool.or_assoc] using exec

#print axioms scanHitRow_runs
#print axioms scanHitRows_runs

end WidthPaper.ReductionComplete.Normalize

