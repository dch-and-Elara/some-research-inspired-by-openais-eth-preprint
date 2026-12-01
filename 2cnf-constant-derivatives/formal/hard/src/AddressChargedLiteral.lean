import AddressChargedBits
import AddressKeyOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

private def codeBySign (i : Fin 3) (p : Bool) : Block 12 :=
  (chargeBit true).seq ((chargeBit p).seq ((chargeScan (idBank i) p).seq (chargeBit (!p))))

def encodeKeySlot (i : Fin 3) : Block 12 :=
  Block.test (fun v => v (signBank i) == some true) (codeBySign i true) (codeBySign i false)

def codedSlot (s : Store 12) (i : Fin 3) (l : RankedLiteral) : Store 12 :=
  put (put (put s (idBank i) []) 10 ((s 10).drop (literalKeyBits l).length))
    7 ((literalKeyBits l).reverse ++ s 7)

private theorem codeBySign_runs (s : Store 12) (i : Fin 3) (p : Bool) (n : Nat)
    (id : s (idBank i) = marks n) :
    (codeBySign i p).Run s (3*n+7) (codedSlot s i (p,n)) := by
  let m := put (put s 10 (s 10).tail) 7 (true::s 7)
  let q := put (put m 10 (m 10).tail) 7 (p::m 7)
  let r := put (put (put q (idBank i) []) 10 ((q 10).drop (marks n).length))
    7 (List.replicate (marks n).length p ++ q 7)
  have before₁ := chargeBit_runs true s
  have before₂ := chargeBit_runs p m
  have key : q (idBank i) = marks n := by fin_cases i <;> exact id
  have unary := chargeScan_runs (idBank i) (by fin_cases i <;> decide) (by fin_cases i <;> decide) p q _ key
  have last := chargeBit_runs (!p) r
  have e₇ : r 7 = List.replicate n p ++ p::true::s 7 := by
    change List.replicate (marks n).length p ++ p::true::s 7 = _
    rw [marks_len]
  have drop₁ : r 10 = (s 10).drop (2+n) := by
    change (s 10).tail.tail.drop (marks n).length = _
    rw [marks_len,← List.drop_one,← List.drop_one,List.drop_drop,List.drop_drop]
    congr 1
    omega
  have drop₂ : (r 10).tail = (s 10).drop ((literalKeyBits (p,n)).length) := by
    rw [drop₁,← List.drop_one,List.drop_drop]
    simp only [literalKeyBits,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
    congr 1
    omega
  have bits : (!p)::r 7 = (literalKeyBits (p,n)).reverse ++ s 7 := by
    rw [e₇]
    simp only [literalKeyBits,List.reverse_cons,List.reverse_append,
      List.reverse_replicate,List.append_assoc,List.cons_append]
    rfl
  rw [drop₂,bits] at last
  have final : put (put r 10 ((s 10).drop (literalKeyBits (p,n)).length))
      7 ((literalKeyBits (p,n)).reverse ++ s 7) = codedSlot s i (p,n) := by
    funext j
    by_cases a : j = 10 <;> by_cases b : j = 7 <;> by_cases c : j = idBank i <;>
      simp_all [r,q,m,codedSlot,put]
  rw [final] at last
  have joined := Block.seq_run before₁ (Block.seq_run before₂ (Block.seq_run unary last))
  have time : 2+(2+(3*(marks n).length+1+2)) = 3*n+7 := by simp; omega
  rwa [time] at joined

theorem encodeKeySlot_runs (s : Store 12) (i : Fin 3) (l : RankedLiteral)
    (id : s (idBank i) = marks l.2) (sg : s (signBank i) = [l.1]) :
    (encodeKeySlot i).Run s (3*l.2+8) (codedSlot s i l) := by
  rcases l with ⟨p,n⟩
  have verdict : (tops s (signBank i) == some true) = p := by simp [tops,sg]
  have r := codeBySign_runs s i p n id
  cases p
  · exact Block.test_no verdict r
  · exact Block.test_yes verdict r

#print axioms encodeKeySlot_runs

end WidthPaper.ReductionComplete.Normalize

