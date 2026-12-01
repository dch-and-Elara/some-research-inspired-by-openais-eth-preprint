import ScheduleTruthRows
import ExplicitFields

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def signedRingStore (remaining here base : Nat) (out : Word) : Store 12 :=
  fun j => if j = 0 then marks remaining else if j = 3 then marks here else if j = 4 then marks (here+1)
    else if j = 5 then marks base else if j = 8 then out else []

def signedRingPair (left right : Nat) : List (Nat × Bool) := [(left,false),(right,true)]

private def ringTruth (closing : Bool) : TruthRows :=
  [[(0,false),(if closing then 2 else 1,true)]]

def signedRingStep : Block 12 :=
  (changeOne 0 .pop).seq
    ((Block.test (nonempty 0) (writeTruthRows (ringTruth false)) (writeTruthRows (ringTruth true))).seq
      ((changeOne 3 (.push true)).seq (changeOne 4 (.push true))))

theorem signedRingStep_runs (k a base M : Nat) (out : Word) (fits : a+1 ≤ M ∧ base ≤ M) :
    ∃ t ≤ 24*M+33,
      signedRingStep.Run (signedRingStore (k+1) a base out) t
        (signedRingStore k (a+1) base
          ((numericRowWire (signedRingPair a (if k = 0 then base else a+1))).reverse++out)) := by
  let s := signedRingStore (k+1) a base out
  let ph := signedRingStore k a base out
  let reg := (![a,a+1,base] : Fin 3 → Nat)
  let new := (numericRowWire (signedRingPair a (if k = 0 then base else a+1))).reverse++out
  let q := signedRingStore k a base new
  let r := put q 3 (marks (a+1))
  have first : (changeOne 0 .pop).Run s 2 ph := by
    have p := changeOne_run (0 : Bank 12) .pop s
    have eq : put s 0 (StackOp.apply .pop (s 0)) = ph := by
      funext j
      fin_cases j <;> rfl
    rwa [eq] at p
  have cap (j : Fin 3) : reg j ≤ M := by
    fin_cases j
    · exact (Nat.le_succ a).trans fits.1
    · exact fits.1
    · exact fits.2
  have fixed (c : Bool) : ∃ t ≤ 24*M+26, (writeTruthRows (ringTruth c)).Run ph t
      (signedRingStore k a base ((numericRowWire (signedRingPair a (if c then base else a+1))).reverse++out)) := by
    have sml : ∀ row ∈ ringTruth c, row.length ≤ 3 := by cases c <;> decide
    obtain ⟨u,hu,run⟩ := writeTruthRows_runs (ringTruth c) reg ph (by intro i; fin_cases i <;> rfl)
      rfl rfl M cap sml
    have len : (ringTruth c).length = 1 := rfl
    rw [len,Nat.mul_one] at hu
    refine ⟨u,hu,?_⟩
    cases c <;>
      simpa only [ringTruth,reg,if_true,if_false,List.map_cons,List.map_nil,numericCNFWire,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,signedRingPair,show ph 8 = out from rfl,
        ph,show ∀ x, put (signedRingStore k a base out) 8 x = signedRingStore k a base x from
          fun x => funext fun j => by fin_cases j <;> rfl] using run
  have dispatch : ∃ t ≤ 24*M+27,
      (Block.test (nonempty 0) (writeTruthRows (ringTruth false)) (writeTruthRows (ringTruth true))).Run ph t q := by
    cases k with
    | zero =>
      obtain ⟨u,hu,P⟩ := fixed true
      exact ⟨u+1,by omega,Block.test_no (cond := nonempty 0) (yes := writeTruthRows (ringTruth false)) rfl P⟩
    | succ k =>
      obtain ⟨u,hu,P⟩ := fixed false
      exact ⟨u+1,by omega,Block.test_yes (cond := nonempty 0) (no := writeTruthRows (ringTruth true)) rfl P⟩
  obtain ⟨u,hu,body⟩ := dispatch
  have A : (changeOne 3 (.push true)).Run q 2 r := changeOne_run ..
  have B : (changeOne 4 (.push true)).Run r 2 (signedRingStore k (a+1) base new) := by
    have p := changeOne_run (4 : Bank 12) (.push true) r
    have eq : put r 4 (StackOp.apply (.push true) (r 4)) = signedRingStore k (a+1) base new := by
      funext j
      fin_cases j <;> rfl
    rwa [eq] at p
  exact ⟨2+(u+(2+2)),by omega,Block.seq_run first (Block.seq_run body (Block.seq_run A B))⟩

def signedRingRows : Nat → Nat → Nat → Emitter.RawCNF
  | 0, _, _ => []
  | k+1, a, base => signedRingPair a (if k = 0 then base else a+1)::signedRingRows k (a+1) base

def signedRingBlock : Block 12 := Block.loop (nonempty 0) signedRingStep

/-- Physically emit a single implication cycle in consecutive copy IDs.
Every source copy has one negative occurrence in these clauses. -/
theorem signedRingBlock_runs (k a base M : Nat) (out : Word) (fits : a+k ≤ M ∧ base ≤ M) :
    ∃ t ≤ (24*M+34)*k+1, signedRingBlock.Run (signedRingStore k a base out) t
      (signedRingStore 0 (a+k) base ((numericCNFWire (signedRingRows k a base)).reverse++out)) := by
  induction k generalizing a out with
  | zero =>
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,signedRingRows,numericCNFWire,
      List.flatMap_nil,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, signedRingBlock.Run (signedRingStore 0 a base out) t (signedRingStore 0 a base out)
        from ⟨1,le_rfl,Block.loop_done rfl⟩)
  | succ k ih =>
    obtain ⟨u,hu,A⟩ := signedRingStep_runs k a base M out ⟨by have := fits.1; omega,fits.2⟩
    obtain ⟨v,hv,B⟩ := ih (a+1)
      ((numericRowWire (signedRingPair a (if k = 0 then base else a+1))).reverse++out)
      ⟨by have := fits.1; omega,fits.2⟩
    have more : nonempty 0 (tops (signedRingStore (k+1) a base out)) = true := rfl
    have all := Block.loop_step more A B
    rw [show a+1+k = a+(k+1) by omega] at all
    refine ⟨u+v+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · simpa only [signedRingBlock,signedRingRows,numericCNFWire,List.flatMap_cons,
        List.reverse_append,List.append_assoc] using all

private theorem ringRows_list (L a base : Nat) :
    signedRingRows (L+1) a base =
      (List.range L).map (fun j => signedRingPair (a+j) (a+j+1))++[signedRingPair (a+L) base] := by
  induction L generalizing a with
  | zero => simp [signedRingRows]
  | succ L ih =>
    rw [signedRingRows,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [Nat.succ_ne_zero,if_false,Nat.add_zero,List.cons_append]
    have eq : (fun j => signedRingPair (a+1+j) (a+1+j+1)) =
        (fun j => signedRingPair (a+(j+1)) (a+(j+1)+1)) := by
      funext j
      rw [show a+1+j = a+(j+1) by omega]
    rw [eq,show a+1+L = a+(L+1) by omega]
    rfl

open CopyParity.CNF in
theorem signedRingRows_exact {N : Nat} (L : Nat) (i : Fin N) :
    let f := SignedLift.numbering N L
    let base := i.val*(L+1)
    signedRingRows (L+1) base base =
      (groupCycle (L := L) i).map fun e =>
        [((f e.1.1).val,e.1.2),((f e.2.1).val,e.2.2)] := by
  dsimp only
  rw [ringRows_list,groupCycle,List.map_append,List.map_ofFn,List.map_singleton]
  congr 1
  · rw [List.ofFn_eq_map]
    simp only [← List.map_coe_finRange,List.map_map]
    apply List.map_congr_left
    intro j _
    change [(i.val*(L+1)+j.val,false),(i.val*(L+1)+j.val+1,true)] =
      [(j.val+(L+1)*i.val,false),(j.val+1+(L+1)*i.val,true)]
    rw [Nat.mul_comm (L+1) i.val]
    rw [Nat.add_comm (i.val*(L+1)) j.val,
      Nat.add_right_comm j.val (i.val*(L+1)) 1]
  · change [[(i.val*(L+1)+L,false),(i.val*(L+1),true)]] =
      [[(L+(L+1)*i.val,false),(0+(L+1)*i.val,true)]]
    rw [Nat.zero_add,Nat.mul_comm (L+1) i.val,Nat.add_comm L (i.val*(L+1))]

#print axioms signedRingRows_exact
#print axioms signedRingStep_runs
#print axioms signedRingBlock_runs

end WidthPaper.ReductionComplete.Normalize

