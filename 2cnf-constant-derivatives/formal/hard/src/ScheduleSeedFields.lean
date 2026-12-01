import ScheduleLoop
import AddressGateInputPoly

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

private def dropBits {w : Nat} (j : Bank w) : Nat → Block w
  | 0 => Block.skip
  | r+1 => (changeOne j .pop).seq (dropBits j r)

private theorem dropBits_runs {w : Nat} (j : Bank w) (r : Nat) (q : Store w) :
    (dropBits j r).Run q (2*r+1) (put q j ((q j).drop r)) := by
  induction r generalizing q with
  | zero => simpa only [dropBits,Nat.mul_zero,Nat.zero_add,List.drop_zero,put_same] using Block.skip_run q
  | succ r ih =>
    have a := changeOne_run j .pop q
    let m := put q j (q j).tail
    have b := ih m
    have E : put m j ((m j).drop r) = put q j ((q j).drop (r+1)) := by
      rw [show m j = (q j).tail from put_here ..,← List.drop_one,List.drop_drop,
        show 1+r = r+1 from Nat.add_comm ..]
      exact put_again ..
    rw [E] at b
    have joined := Block.seq_run a b
    have cost : 2+(2*r+1) = 2*(r+1)+1 := by omega
    rw [cost] at joined
    exact joined

private def fromFresh (j : Bank 18) (back : Nat) : Block 18 :=
  (assignBank 6 j 19).seq (dropBits j back)

private theorem fromFresh_runs (q : Store 18) (j : Bank 18) (h : j ≠ 6) (d : j ≠ 19) (fresh back : Nat)
    (src : q 6 = marks fresh) (scratch : q 19 = []) :
    (fromFresh j back).Run q (3*(q j).length+1+(6*fresh+2)+(2*back+1))
      (put q j (marks (fresh-back))) := by
  let mid := put q j (marks fresh)
  have a := assignBank_runs (6 : Bank 18) j 19 h.symm (by decide) d q scratch
  rw [src,marks_len] at a
  have b := dropBits_runs j back mid
  have drop : (marks fresh).drop back = marks (fresh-back) := by simp [marks]
  rw [show mid j = marks fresh from put_here ..,drop,
    show put mid j (marks (fresh-back)) = put q j (marks (fresh-back)) from put_again ..] at b
  exact Block.seq_run a b

def seedEntryStore (table seed : Word) (n k fresh : Nat) : Store 18 :=
  fun j => if j = 0 then table else if j = 18 then marks k else if j = 2 then marks (2*n)
    else if j = 15 then marks n else if j = 6 then marks fresh else if j = 7 then seed else []

def primedScheduleStore (table seed : Word) (n k : Nat) (zero : Bool) : Store 18 :=
  let inputs := 2*n+k+(if zero then 1 else 0)
  fun j => if j = 0 then table else if j = 1 then List.replicate k false else if j = 2 then marks (2*n)
    else if j = 5 then marks 1 else if j = 6 then marks (2*n+k+seedExtra zero)
    else if j = 7 then seed else if j = 10 then marks (inputs+(if zero then 2 else 0))
    else if j = 11 then marks (inputs+(if zero then 3 else 0))
    else if j = 12 then marks (inputs+1) else if j = 15 then marks n
    else if j = 16 then [true] else if j = 17 then [false] else if j = 18 then marks (2*n+k)
    else []

private def seedBitsOp (_ : Tops 18) (j : Bank 18) : StackOp :=
  if j = 5 ∨ j = 16 then .push true else if j = 17 then .push false else .keep

private def zeroToOne (j : Bank 18) : Option (Bool → Bool) :=
  if j = 1 then some (fun _ => false) else none

def primeSchedule (zero : Bool) : Block 18 :=
  (all 18 zeroToOne).seq ((Block.atom seedBitsOp).seq
    ((fromFresh 10 2).seq ((fromFresh 11 (if zero then 1 else 2)).seq
      ((fromFresh 12 (if zero then 3 else 1)).seq (fromFresh 18 (if zero then 5 else 2))))))

theorem primeSchedule_runs (table seed : Word) (n k : Nat) (zero : Bool) :
    ∃ t ≤ 3*k+30*(2*n+k+6)+80,
      (primeSchedule zero).Run (seedEntryStore table seed n k (2*n+k+seedExtra zero)) t
        (primedScheduleStore table seed n k zero) := by
  let u := 2*n+k+seedExtra zero
  let q := seedEntryStore table seed n k u
  let a := put (put q 18 []) 1 (List.replicate k false)
  let b := put (put (put a 5 (marks 1)) 16 [true]) 17 [false]
  have scan := all_run (18 : Bank 18) zeroToOne q
  have sa : FinalHard.Blocks.scanned 18 zeroToOne q (q 18) [] = a := by
    funext j
    by_cases e : j = 18
    · subst j
      rfl
    · rw [scanned_other _ _ e]
      by_cases d : j = 1
      · subst j
        simp [a,q,seedEntryStore,zeroToOne,List.map_const']
      · simp [a,zeroToOne,put,e,d]
  rw [sa,show q 18 = marks k from rfl,marks_len] at scan
  have bits := Block.atom_run seedBitsOp a
  have sb : update (seedBitsOp (tops a)) a = b := by funext j; fin_cases j <;> rfl
  rw [sb] at bits
  let n11 := if zero then 1 else 2
  let n12 := if zero then 3 else 1
  let n18 := if zero then 5 else 2
  let c := put b 10 (marks (u-2))
  let d := put c 11 (marks (u-n11))
  let e := put d 12 (marks (u-n12))
  have z10 := fromFresh_runs b 10 (by decide) (by decide) u 2 rfl rfl
  have z11 := fromFresh_runs c 11 (by decide) (by decide) u n11 rfl rfl
  have z12 := fromFresh_runs d 12 (by decide) (by decide) u n12 rfl rfl
  have z18 := fromFresh_runs e 18 (by decide) (by decide) u n18 rfl rfl
  have out : put e 18 (marks (u-n18)) = primedScheduleStore table seed n k zero := by
    funext j
    cases zero <;> fin_cases j <;> rfl
  rw [out] at z18
  have run := Block.seq_run scan (Block.seq_run bits (Block.seq_run z10 (Block.seq_run z11 (Block.seq_run z12 z18))))
  refine ⟨_,?_,run⟩
  have L10 : (b 10).length = 0 := rfl
  have L11 : (c 11).length = 0 := rfl
  have L12 : (d 12).length = 0 := rfl
  have L18 : (e 18).length = 0 := rfl
  rw [L10,L11,L12,L18]
  cases zero <;> simp [u,n11,n12,n18,seedExtra] <;> omega

#print axioms primeSchedule_runs

end WidthPaper.ReductionComplete.Normalize
