import SignedMachineScope

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

/-- A true growing index and decreasing unary count around an arbitrary
ordinary retained-frame body. There is no recursion on the input term in
the finite-control program. -/
def ordinaryOrdinalLoop {d : Nat} (body : Block d) (index fuel : Bank d) : Block d :=
  Block.loop (nonempty fuel)
    (body.seq ((changeOne index (.push true)).seq (changeOne fuel .pop)))

def ordinalLoopFrame {d : Nat} (s : Store d) (index fuel : Bank d) (i n : Nat) : Store d :=
  put (put s index (marks i)) fuel (marks n)

theorem ordinalLoopFrame_index {d : Nat} (s : Store d) (index fuel : Bank d)
    (ne : index ≠ fuel) (i n : Nat) : ordinalLoopFrame s index fuel i n index = marks i :=
  (put_other _ ne _).trans (put_here ..)

theorem ordinalLoopFrame_fuel {d : Nat} (s : Store d) (index fuel : Bank d)
    (i n : Nat) : ordinalLoopFrame s index fuel i n fuel = marks n := put_here ..

private theorem tickCursor_runs {d : Nat} (s : Store d) (index fuel : Bank d)
    (ne : index ≠ fuel) (i n : Nat) :
    ((changeOne index (.push true)).seq (changeOne fuel .pop)).Run
      (ordinalLoopFrame s index fuel i (n+1)) 4 (ordinalLoopFrame s index fuel (i+1) n) := by
  let q := ordinalLoopFrame s index fuel i (n+1)
  let r := put q index (marks (i+1))
  have A := changeOne_run index (.push true) q
  have read : q index=marks i := ordinalLoopFrame_index s index fuel ne i (n+1)
  rw [read,show StackOp.apply (.push true) (marks i)=marks (i+1) from rfl] at A
  have B := changeOne_run fuel .pop r
  have e : r fuel=marks (n+1) :=
    (put_other _ ne.symm _).trans (ordinalLoopFrame_fuel s index fuel i (n+1))
  have f : put r fuel (marks n) = ordinalLoopFrame s index fuel (i+1) n := by
    dsimp only [r,q,ordinalLoopFrame]
    rw [put_commute _ fuel index _ _ ne.symm,put_again,put_again]
  rw [e,show StackOp.apply .pop (marks (n+1))=marks n from rfl,f] at B
  exact Block.seq_run A B

set_option maxHeartbeats 1800000 in
/-- Same-run finite iteration: every actual state transition is charged,
and the fuel, index and retained outputs are checked at the same endpoint. -/
theorem ordinaryOrdinalLoop_runs {d : Nat} (body : Block d) (index fuel : Bank d)
    (ne : index ≠ fuel) (state : Nat → Store d) (a k U : Nat)
    (piece : ∀ j : Nat, j<k → ∃ t≤U,
      body.Run (ordinalLoopFrame (state (a+j)) index fuel (a+j) (k-j)) t
        (ordinalLoopFrame (state (a+j+1)) index fuel (a+j) (k-j))) :
    ∃ t≤(U+5)*k+1,
      (ordinaryOrdinalLoop body index fuel).Run (ordinalLoopFrame (state a) index fuel a k) t
        (ordinalLoopFrame (state (a+k)) index fuel (a+k) 0) := by
  induction k generalizing a with
  | zero =>
    have off : nonempty fuel (tops (ordinalLoopFrame (state a) index fuel a 0)) = false := by
      rw [read_nonempty,ordinalLoopFrame_fuel]
      rfl
    exact ⟨1,by simp,by simpa only [Nat.add_zero,ordinaryOrdinalLoop] using
      (Block.loop_done (B:=body.seq ((changeOne index (.push true)).seq (changeOne fuel .pop))) off)⟩
  | succ k ih =>
    obtain ⟨u,hu,A⟩ := piece 0 (Nat.succ_pos _)
    rw [Nat.add_zero a,Nat.sub_zero] at A
    have P (j : Nat) (hj : j<k) : ∃ t≤U,
        body.Run (ordinalLoopFrame (state (a+1+j)) index fuel (a+1+j) (k-j)) t
          (ordinalLoopFrame (state (a+1+j+1)) index fuel (a+1+j) (k-j)) := by
      obtain ⟨t,ht,R⟩ := piece (j+1) (Nat.succ_lt_succ hj)
      have e : a+(j+1)=a+1+j := by omega
      rw [e,show k+1-(j+1)=k-j by omega] at R
      exact ⟨t,ht,R⟩
    obtain ⟨v,hv,B⟩ := ih (a+1) P
    have go : nonempty fuel (tops (ordinalLoopFrame (state a) index fuel a (k+1))) = true := by
      rw [read_nonempty,ordinalLoopFrame_fuel]
      rfl
    have E := Block.loop_step go (Block.seq_run A (tickCursor_runs (state (a+1)) index fuel ne a k)) B
    rw [show a+1+k=a+(k+1) by omega] at E
    refine ⟨u+4+v+1,?_,E⟩
    rw [Nat.mul_succ]
    omega

#print axioms ordinaryOrdinalLoop_runs
end WidthPaper.ReductionComplete.Normalize
