import ScheduleBagFields
import ScheduleUnaryEqual

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

/-- Read one actual tagged unary scalar from a positive bag table. -/
def readBagNatural (dst : Bank 12) (ne₀ : (0 : Bank 12) ≠ dst)
    (ne₂ : (2 : Bank 12) ≠ dst) : Block 12 :=
  (changeOne 0 .pop).seq (readTagAt 0 2 dst (by decide) ne₀ ne₂)

theorem readBagNatural_runs (dst : Bank 12) (ne₀ : (0 : Bank 12) ≠ dst)
    (ne₂ : (2 : Bank 12) ≠ dst) (s : Store 12) (n : Nat) (tail : Word)
    (read : s 0 = scalarRecord (.inr n) ++ tail) (empty : s dst = []) :
    (readBagNatural dst ne₀ ne₂).Run s (2*n+4) (put (put s 0 tail) dst (marks n)) := by
  let q := put s 0 (ordinalField n ++ tail)
  have A := changeOne_run (0 : Bank 12) .pop s
  have read' : s 0 = true::(ordinalField n ++ tail) := read
  simp only [read',StackOp.apply,List.tail_cons] at A
  have E : q dst = [] := (put_other _ ne₀.symm _).trans empty
  have B := readTagAt_runs 0 2 dst (by decide) ne₀ ne₂ q (marks n) tail rfl
  rw [E,marks_rev,marks_len,List.append_nil] at B
  change (readTagAt 0 2 dst (by decide) ne₀ ne₂).Run q (2*n+2)
    (put (put (put s 0 (ordinalField n++tail)) 0 tail) dst (marks n)) at B
  rw [put_again] at B
  simpa only [readBagNatural,show 2+(2*n+2)=2*n+4 by omega] using Block.seq_run A B

def bagMemberStore (wire : Word) (f n : Nat) (b : Bool) : Store 12 :=
  fun j => if j=0 then wire else if j=1 then marks f else if j=4 then marks n
    else if j=8 then marks b.toNat else []

private def memberOps (v : Tops 12) (j : Bank 12) : StackOp :=
  if j=1 ∨ j=12 then .pop
  else if j=8 && v 12 == some true && !nonempty 8 v then .push true else .keep

private def memberConsume : Block 12 := Block.atom memberOps

private theorem memberConsume_runs (w : Word) (f n : Nat) (b h : Bool) :
    memberConsume.Run (put (bagMemberStore w (f+1) n b) 12 [h]) 2
      (bagMemberStore w f n (b || h)) := by
  have A := Block.atom_run memberOps (put (bagMemberStore w (f+1) n b) 12 [h])
  have fmt : update (memberOps (tops (put (bagMemberStore w (f+1) n b) 12 [h])))
      (put (bagMemberStore w (f+1) n b) 12 [h]) =
      bagMemberStore w f n (b || h) := by
    funext j
    cases b <;> cases h <;> fin_cases j <;> rfl
  rw [fmt] at A
  exact A

private def memberScanStep : Block 12 :=
  (readBagNatural 3 (by decide) (by decide)).seq
    ((unaryEqualAt 3 4 (by decide) (by decide) (by decide)).seq
      ((clear 3).seq memberConsume))

private theorem memberScanStep_runs (u n f M : Nat) (w : Word) (b : Bool)
    (fit : u ≤ M) :
    ∃ t ≤ 9*M+41,
      memberScanStep.Run
        (bagMemberStore (scalarRecord (.inr u)++w) (f+1) n b) t
        (bagMemberStore w f n (b || decide (u=n))) := by
  let s := bagMemberStore (scalarRecord (.inr u)++w) (f+1) n b
  let q := bagMemberStore w (f+1) n b
  let r := put q 3 (marks u)
  have A := readBagNatural_runs 3 (by decide) (by decide) s u w rfl rfl
  have fmt : put (put s 0 w) 3 (marks u) = r := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at A
  obtain ⟨v,hv,B⟩ := unaryEqualAt_runs 3 4 (by decide) (by decide) (by decide)
    r u n (put_here ..) rfl rfl rfl
  let bit := decide (u=n)
  let p := put r 12 [bit]
  have cv : put r 12 (decide (u=n)::r 12) = p := rfl
  rw [cv] at B
  have C := clear_run (3 : Bank 12) p
  have Cfmt : put p 3 [] = put q 12 [bit] := by
    funext j
    fin_cases j <;> rfl
  rw [Cfmt,show p 3 = marks u from rfl,marks_len] at C
  have move := Block.seq_run A (Block.seq_run B (Block.seq_run C (memberConsume_runs w f n b bit)))
  exact ⟨(2*u+4)+(v+((3*u+1)+2)),by have le := Nat.min_le_left u n; omega,move⟩

def memberScan : Block 12 := Block.loop (nonempty 1) memberScanStep

theorem memberScan_runs (xs : List Nat) (tail : Word) (v M : Nat) (b : Bool)
    (fit : ∀ n ∈ xs, n ≤ M) :
    ∃ t ≤ (9*M+42)*xs.length+1,
      memberScan.Run (bagMemberStore (vertexRecords xs++tail) xs.length v b) t
        (bagMemberStore tail 0 v (b || decide (v ∈ xs))) := by
  induction xs generalizing b with
  | nil =>
    have stop : nonempty (1 : Bank 12) (tops (bagMemberStore tail 0 v b)) = false := rfl
    simpa only [vertexRecords,List.map_nil,scalarStream,List.flatMap_nil,List.nil_append,
      List.length_nil,Nat.mul_zero,Nat.zero_add,List.not_mem_nil,decide_false,Bool.or_false] using
      (show ∃ t ≤ 1, memberScan.Run (bagMemberStore tail 0 v b) t (bagMemberStore tail 0 v b)
        from ⟨1,le_rfl,Block.loop_done stop⟩)
  | cons n xs ih =>
    let rest := vertexRecords xs++tail
    obtain ⟨a,ha,A⟩ := memberScanStep_runs n v xs.length M rest b (fit n List.mem_cons_self)
    obtain ⟨c,hc,C⟩ := ih (b || decide (n=v)) (fun j hj => fit j (List.mem_cons_of_mem _ hj))
    have go : nonempty (1 : Bank 12)
        (tops (bagMemberStore (scalarRecord (.inr n)++rest) (xs.length+1) v b)) = true := rfl
    have append : vertexRecords (n::xs)++tail = scalarRecord (.inr n)++rest := by
      simp only [vertexRecords,List.map_cons,scalarStream,List.flatMap_cons,List.append_assoc,rest]
    have seen : (b || decide (n=v) || decide (v ∈ xs)) = (b || decide (v ∈ n::xs)) := by
      by_cases eq : n=v
      · subst n
        simp
      · simp only [eq,decide_false,Bool.or_false]
        have e : (v ∈ n::xs) ↔ v ∈ xs := by
          simp only [List.mem_cons]
          exact or_iff_right (Ne.symm eq)
        simp only [e]
    rw [seen] at C
    refine ⟨a+c+1,by rw [List.length_cons,Nat.mul_succ]; omega,?_⟩
    rw [append,List.length_cons]
    exact Block.loop_step go A C

/-- Decide membership of an endpoint in the next full physical bag.
Even an early successful comparison charges scanning the rest of that bag. -/
def readNextBag : Block 12 :=
  (readBagNatural 1 (by decide) (by decide)).seq memberScan

theorem readNextBag_runs (bag : List Nat) (tail : Word) (v M : Nat) (b : Bool)
    (fit : ∀ n ∈ bag, n ≤ M) :
    ∃ t ≤ (9*M+44)*bag.length+5,
      readNextBag.Run (bagMemberStore (bagRecord bag++tail) 0 v b) t
        (bagMemberStore tail 0 v (b || decide (v ∈ bag))) := by
  let s := bagMemberStore (bagRecord bag++tail) 0 v b
  let rest := vertexRecords bag++tail
  have A := readBagNatural_runs 1 (by decide) (by decide) s bag.length rest
    (by change bagRecord bag++tail = _; simp only [bagRecord,rest,List.append_assoc]) rfl
  have fmt : put (put s 0 rest) 1 (marks bag.length) =
      bagMemberStore rest bag.length v b := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at A
  obtain ⟨u,hu,B⟩ := memberScan_runs bag tail v M b fit
  refine ⟨(2*bag.length+4)+u,?_,Block.seq_run A B⟩
  rw [show 9*M+44 = (9*M+42)+2 by omega,Nat.add_mul]
  omega

#print axioms readBagNatural_runs
#print axioms readNextBag_runs

end WidthPaper.ReductionComplete.Normalize
