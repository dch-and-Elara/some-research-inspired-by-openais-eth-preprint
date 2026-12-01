import ScheduleCrownSelect
import ScheduleEndpointWrite

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev candidates := WidthPaper.ReductionComplete.Normalize.endpointWire
private abbrev filterLeft := firstBanks 12 14
private abbrev flag := nextBanks 12 14 crownSelectorFlag
private abbrev blank : Store 14 := fun _ => []

def endpointFilterStore (input : Word) (rank bit : Nat) (out : Word) : Store 12 :=
  fun k => if k = 0 then input else if k = 4 then marks rank else if k = 5 then marks bit
    else if k = 8 then out else []

private def wantBit (want : Bool) (v : Tops 28) : Bool :=
  (v flag == some true) == want

private def copyEndpoint : Block 12 :=
  writeEndpoint 3 8 9

private def endpointAdvance : Block 12 :=
  (clear 3).seq (changeOne 4 (.push true))

private def endpointFilterStep (want : Bool) : Block 28 :=
  (liftBlock filterLeft (readTagAt 0 2 3 (by decide) (by decide) (by decide))).seq
    ((crownBitAfter (4 : Bank 12) 5).seq
      ((Block.test (wantBit want) (liftBlock filterLeft copyEndpoint) Block.skip).seq
        ((liftBlock (nextBanks 12 14) (clear crownSelectorFlag)).seq
          (liftBlock filterLeft endpointAdvance))))

private def endpointItem (v : Nat) : Word := (ordinalField v).reverse

private theorem wantBit_exact (s : Store 12) (b want : Bool) :
    wantBit want (tops (twoStores s (bitProbeOutput b))) = (b == want) := by
  unfold wantBit tops
  rw [twoStores_right,crownSelectorFlag_exact]
  cases b <;> rfl

private theorem copyEndpoint_runs (input : Word) (v i j : Nat) (out : Word) :
    let s := put (endpointFilterStore input i j out) 3 (marks v)
    let dst := put (endpointFilterStore input i j (endpointItem v++out)) 3 (marks v)
    copyEndpoint.Run s (12*v+6) dst := by
  dsimp only
  let s := put (endpointFilterStore input i j out) 3 (marks v)
  have A := writeEndpoint_runs (3 : Bank 12) 8 9 (by decide) (by decide) (by decide) s v rfl rfl
  have fmt : put s 8 ((ordinalField v).reverse++s 8) =
      put (endpointFilterStore input i j (endpointItem v++out)) 3 (marks v) := by
    funext k
    fin_cases k <;> rfl
  rwa [fmt] at A

private theorem endpointAdvance_runs (input : Word) (v i j : Nat) (out : Word) :
    endpointAdvance.Run (put (endpointFilterStore input i j out) 3 (marks v)) (3*v+3)
      (endpointFilterStore input (i+1) j out) := by
  let s := endpointFilterStore input i j out
  let q := put s 3 (marks v)
  have A := clear_run (3 : Bank 12) q
  have fmt : put q 3 [] = s := by rw [show put q 3 [] = put s 3 [] from put_again ..,← show s 3 = [] from rfl,put_same]
  rw [fmt,show q 3 = marks v from rfl,marks_len] at A
  have B := changeOne_run (4 : Bank 12) (.push true) s
  have form : put s 4 (StackOp.apply (.push true) (s 4)) =
      endpointFilterStore input (i+1) j out := by
    funext k
    fin_cases k <;> rfl
  rw [form] at B
  rw [show 3*v+3 = (3*v+1)+2 by omega]
  exact Block.seq_run A B

private theorem endpointFilterStep_runs (v rank bit M : Nat) (tail out : Word) (want : Bool)
    (vl : v ≤ M) (rl : rank ≤ M) (bl : bit ≤ M) :
    ∃ t ≤ (11*M+11)*M+32*M+22,
      (endpointFilterStep want).Run (twoStores (endpointFilterStore (ordinalField v++tail) rank bit out) blank) t
        (twoStores (endpointFilterStore tail (rank+1) bit
          (if rank.testBit bit == want then endpointItem v++out else out)) blank) := by
  let s := endpointFilterStore (ordinalField v++tail) rank bit out
  let q := put (endpointFilterStore tail rank bit out) 3 (marks v)
  let bitValue := rank.testBit bit
  let w := if bitValue == want then endpointItem v++out else out
  let dst := put (endpointFilterStore tail rank bit w) 3 (marks v)
  have A := readTagAt_runs (0 : Bank 12) 2 3 (by decide) (by decide) (by decide) s (marks v) tail rfl
  have read : put (put s 0 tail) 3 ((marks v).reverse++s 3) = q := by
    rw [show s 3 = [] from rfl,List.append_nil,marks_rev]
    funext k
    fin_cases k <;> rfl
  rw [read,marks_len] at A
  obtain ⟨t,ht,B⟩ := crownBitAfter_runs (4 : Bank 12) 5 q rank bit M rfl rfl rl
  let write := liftBlock filterLeft copyEndpoint
  have cond := wantBit_exact q bitValue want
  have bridge : ∃ u ≤ 12*v+7,
      (Block.test (wantBit want) write Block.skip).Run (twoStores q (bitProbeOutput bitValue)) u
        (twoStores dst (bitProbeOutput bitValue)) := by
    by_cases h : (bitValue == want) = true
    · have go := cond.trans h
      refine ⟨12*v+7,le_rfl,?_⟩
      have run := Block.test_yes (no := Block.skip) go
        (lift_first_run (bitProbeOutput bitValue) (copyEndpoint_runs tail v rank bit out))
      simpa only [dst,w,h,if_true] using run
    · have stop : (bitValue == want) = false := Bool.eq_false_iff.mpr h
      have no := Block.test_no (yes := write) (cond.trans stop)
        (Block.skip_run (twoStores q (bitProbeOutput bitValue)))
      exact ⟨2,by omega,by simpa only [dst,w,stop,Bool.false_eq_true,if_false] using no⟩
  obtain ⟨u,hu,C⟩ := bridge
  have D := lift_next_run dst (clearCrownSelector_runs bitValue)
  have E := lift_first_run blank (endpointAdvance_runs tail v rank bit w)
  have cost := Nat.mul_le_mul_left (11*M+11) bl
  have flagSize : (bitProbeOutput bitValue crownSelectorFlag).length ≤ 1 := by
    rw [crownSelectorFlag_exact]
    cases bitValue <;> decide
  exact ⟨_,by omega,Block.seq_run (lift_first_run blank A)
    (Block.seq_run B (Block.seq_run C (Block.seq_run D E)))⟩

def endpointFilter (want : Bool) : Block 28 :=
  Block.loop (nonempty (filterLeft 0)) (endpointFilterStep want)

private theorem candidatesCons (v : Nat) (xs : List Nat) :
    candidates (v::xs) = ordinalField v++candidates xs := rfl

theorem endpointFilter_runs (xs : List Nat) (rank bit M : Nat) (out : Word) (want : Bool)
    (values : ∀ v ∈ xs, v ≤ M) (ranks : rank+xs.length ≤ M) (place : bit ≤ M) :
    ∃ t ≤ ((11*M+11)*M+32*M+23)*xs.length+1,
      (endpointFilter want).Run (twoStores (endpointFilterStore (candidates xs) rank bit out) blank) t
        (twoStores (endpointFilterStore [] (rank+xs.length) bit
          ((candidates ((xs.zipIdx rank).filterMap fun (v,i) =>
            if i.testBit bit == want then some v else none)).reverse++out)) blank) := by
  induction xs generalizing rank out with
  | nil =>
    have done : nonempty (filterLeft 0) (tops (twoStores (endpointFilterStore [] rank bit out) blank)) = false := by
      change (twoStores (endpointFilterStore [] rank bit out) blank (filterLeft 0)).head?.isSome = false
      rw [twoStores_left]
      rfl
    exact ⟨1,by simp,by simpa [candidates] using
      (Block.loop_done (B := endpointFilterStep want) done)⟩
  | cons v xs ih =>
    rw [candidatesCons]
    let w := if rank.testBit bit == want then endpointItem v++out else out
    obtain ⟨u,hu,A⟩ := endpointFilterStep_runs v rank bit M (candidates xs) out want
      (values v List.mem_cons_self) (by omega) place
    obtain ⟨t,ht,B⟩ := ih (rank+1) w (fun y hy => values y (List.mem_cons_of_mem _ hy)) (by simp only [List.length_cons] at ranks; omega)
    have keep : nonempty (filterLeft 0)
        (tops (twoStores (endpointFilterStore (ordinalField v++candidates xs) rank bit out) blank)) = true := by
      change (twoStores (endpointFilterStore (ordinalField v++candidates xs) rank bit out)
        blank (filterLeft 0)).head?.isSome = true
      rw [twoStores_left]
      change ((StackLookup.field (marks v)++candidates xs).head?).isSome = true
      cases v <;> rfl
    have all := Block.loop_step keep A B
    refine ⟨u+t+1,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · rw [show rank+1+xs.length = rank+(v::xs).length by simp; omega] at all
      cases h : rank.testBit bit == want <;>
        simpa only [endpointFilter,List.zipIdx_cons,List.filterMap_cons,h,Bool.false_eq_true,if_false,
          if_true,Option.map_some,List.nil_append,candidatesCons,List.reverse_append,List.append_assoc,w,endpointItem] using all

#print axioms endpointFilter_runs

end WidthPaper.ReductionComplete.Normalize
