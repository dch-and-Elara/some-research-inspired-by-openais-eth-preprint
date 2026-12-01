import AddressKeyOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

private def takeRun (sign : Bool) : Block 12 :=
  scan 0 (fun h => h == some sign) (scatter [3])

private theorem takeRun_runs (sign : Bool) (n : Nat) (s : Store 12) (tail : Word)
    (h : s 0 = List.replicate n sign ++ (!sign)::tail) :
    (takeRun sign).Run s (3*n+1) (put (put s 0 ((!sign)::tail)) 3 (marks n++s 3)) := by
  have r := scan_run (0 : Bank 12) (fun x => x == some sign) (scatter [3]) s
    (List.replicate n sign) ((!sign)::tail) h
    (by intro b hb; have e := (List.mem_replicate.mp hb).2; subst b; simp)
    (by cases sign <;> rfl)
  rw [List.length_replicate] at r
  have ok : scanned 0 (scatter [3]) s (List.replicate n sign) ((!sign)::tail) =
      put (put s 0 ((!sign)::tail)) 3 (marks n++s 3) := by
    funext j
    by_cases e : j = 0
    · subst j; rfl
    · rw [scanned_other _ _ e]
      by_cases f : j = 3
      · subst j
        simp [scatter,marks,put,List.map_replicate]
      · simp [scatter,put,e,f]
  rwa [ok] at r

private def takeRunAndStop (p : Bool) : Block 12 :=
  (takeRun p).seq (changeOne 0 .pop)

private theorem takeRunAndStop_runs (p : Bool) (n : Nat) (s : Store 12) (tail : Word)
    (h : s 0 = List.replicate n p ++ (!p)::tail) :
    (takeRunAndStop p).Run s (3*n+3) (put (put s 0 tail) 3 (marks n++s 3)) := by
  have r := takeRun_runs p n s tail h
  let m := put (put s 0 ((!p)::tail)) 3 (marks n++s 3)
  have d := changeOne_run 0 .pop m
  have e : put m 0 (StackOp.apply .pop (m 0)) =
      put (put s 0 tail) 3 (marks n++s 3) := by
    funext j
    by_cases h₀ : j = 0 <;> by_cases h₃ : j = 3 <;>
      simp_all [m,put,StackOp.apply]
  rw [e] at d
  have run := Block.seq_run r d
  have t : 3*n+1+2 = 3*n+3 := by omega
  rwa [t] at run

/-- Scan one present literal from a row-key payload. Its sign is pushed
on bank 6 and its decoded unary ordinal is pushed on bank 3. -/
def decodeKeyLiteral : Block 12 :=
  (changeOne 0 .pop).seq ((takeSign 6).seq
    (Block.test (fun v => v 6 == some true) (takeRunAndStop true) (takeRunAndStop false)))

theorem decodeKeyLiteral_runs (s : Store 12) (l : RankedLiteral) (tail : Word)
    (input : s 0 = literalKeyBits l++tail) :
    decodeKeyLiteral.Run s (3*l.2+8)
      (put (put (put s 0 tail) 6 (l.1::s 6)) 3 (marks l.2++s 3)) := by
  have src : s 0 = true::l.1::(List.replicate l.2 l.1++(!l.1)::tail) := by
    simpa only [literalKeyBits,List.cons_append,List.append_assoc,List.singleton_append] using input
  let m := put s 0 (l.1::(List.replicate l.2 l.1++(!l.1)::tail))
  have a : (changeOne 0 .pop).Run s 2 m := by
    simpa only [m,src,StackOp.apply,List.tail_cons] using changeOne_run 0 .pop s
  let q := put (put m 0 (List.replicate l.2 l.1++(!l.1)::tail)) 6 (l.1::m 6)
  have b := takeSign_runs 6 (by decide) m l.1 (List.replicate l.2 l.1++(!l.1)::tail) rfl
  have c := takeRunAndStop_runs l.1 l.2 q tail rfl
  have flag : (tops q 6 == some true) = l.1 := by
    have h : q 6 = l.1::s 6 := rfl
    simp [tops,h]
  have d : (Block.test (fun v => v 6 == some true) (takeRunAndStop true) (takeRunAndStop false)).Run
      q (3*l.2+3+1) (put (put q 0 tail) 3 (marks l.2++q 3)) := by
    rcases l with ⟨p,n⟩
    cases p
    · exact Block.test_no flag c
    · exact Block.test_yes flag c
  have out : put (put q 0 tail) 3 (marks l.2++q 3) =
      put (put (put s 0 tail) 6 (l.1::s 6)) 3 (marks l.2++s 3) := by
    funext j
    fin_cases j <;> rfl
  rw [out] at d
  have run := Block.seq_run a (Block.seq_run b d)
  have time : 2+(2+(3*l.2+3+1)) = 3*l.2+8 := by omega
  rwa [time] at run

#print axioms decodeKeyLiteral_runs

end WidthPaper.ReductionComplete.Normalize

