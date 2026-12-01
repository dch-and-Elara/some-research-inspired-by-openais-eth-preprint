import SignedClauseWriter

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

abbrev SeenWindow := Option (Nat × Nat)

def updateWindow (p : SeenWindow) (i : Nat) (b : Bool) : SeenWindow :=
  if b then some ((p.map Prod.fst).getD i,i) else p

def scanWindow (p : SeenWindow) (i : Nat) : Word → SeenWindow
  | [] => p
  | b::bs => scanWindow (updateWindow p i b) (i+1) bs

def windowRegs (xs : Word) (i : Nat) (p : SeenWindow) : Store 12 :=
  fun j => if j=0 then xs else if j=3 then marks i
    else if j=4 then marks ((p.map Prod.fst).getD 0) else if j=5 then marks ((p.map Prod.snd).getD 0)
    else if j=8 then marks p.isSome.toNat else []

def oldWindowBound (p : SeenWindow) (U : Nat) : Prop :=
  (p.map Prod.fst).getD 0 ≤ U ∧ (p.map Prod.snd).getD 0 ≤ U

theorem updateWindow_bound (p : SeenWindow) (i U : Nat) (b : Bool)
    (h : oldWindowBound p U) (cap : i ≤ U) :
    oldWindowBound (updateWindow p i b) U := by
  cases b with
  | false => exact h
  | true =>
    cases p with
    | none => exact ⟨cap,cap⟩
    | some k => exact ⟨h.1,cap⟩

private def stampFirst : Block 12 :=
  Block.test (nonempty 8) Block.skip (assignBank 3 4 9)

private def stampSignal : Block 12 :=
  (changeOne 8 .pop).seq (changeOne 8 (.push true))

private def stampWindow : Block 12 :=
  stampFirst.seq ((assignBank 3 5 9).seq stampSignal)

private theorem stampWindow_runs (xs : Word) (i U : Nat) (p : SeenWindow)
    (cap : i ≤ U) (h : oldWindowBound p U) :
    ∃ t ≤ 15*U+11, stampWindow.Run (windowRegs xs i p) t (windowRegs xs i (updateWindow p i true)) := by
  let f := (p.map Prod.fst).getD i
  let s := windowRegs xs i p
  let q := put s 4 (marks f)
  let r := put q 5 (marks i)
  let g := put r 8 []
  have init : ∃ t ≤ 6*i+4, stampFirst.Run s t q := by
    cases hp : p with
    | none =>
      have n : nonempty (8 : Bank 12) (tops s) = false := by
        change (marks p.isSome.toNat).head?.isSome = false
        rw [hp]
        rfl
      have a := assignBank_runs (3 : Bank 12) 4 9 (by decide) (by decide) (by decide) s rfl
      have h₄ : s 4 = [] := by change marks ((p.map Prod.fst).getD 0) = []; rw [hp]; rfl
      have rflF : f = i := by simp [f,hp]
      have eq : put s 4 (marks i) = q := by dsimp only [q]; rw [rflF]
      rw [h₄,List.length_nil,show s 3 = marks i from rfl,marks_len,eq] at a
      exact ⟨(3*0+1+(6*i+2))+1,by omega,Block.test_no n a⟩
    | some fg =>
      have yes : nonempty (8 : Bank 12) (tops s) = true := by
        change (marks p.isSome.toNat).head?.isSome = true
        rw [hp]
        rfl
      have same : q = s := by
        have read : s 4 = marks f := by
          change marks ((p.map Prod.fst).getD 0) = marks f
          simp [f,hp]
        dsimp only [q]
        rw [← read,put_same]
      rw [same]
      exact ⟨2,by omega,Block.test_yes yes (Block.skip_run s)⟩
  obtain ⟨t,ht,T⟩ := init
  have A := assignBank_runs (3 : Bank 12) 5 9 (by decide) (by decide) (by decide) q rfl
  rw [show q 5 = marks ((p.map Prod.snd).getD 0) from rfl,
    show q 3 = marks i from rfl,marks_len,marks_len] at A
  have G := changeOne_run (8 : Bank 12) .pop r
  have pop : put r 8 (StackOp.apply .pop (r 8)) = g := by
    have read : r 8 = marks p.isSome.toNat := rfl
    rw [read]
    cases p <;> rfl
  rw [pop] at G
  have H := changeOne_run (8 : Bank 12) (.push true) g
  have endRegs : put g 8 (StackOp.apply (.push true) (g 8)) = windowRegs xs i (updateWindow p i true) := by
    cases p <;> funext j <;> fin_cases j <;> rfl
  rw [endRegs] at H
  have last := h.2
  exact ⟨t+(3*((p.map Prod.snd).getD 0)+1+(6*i+2)+(2+2)),by omega,
    Block.seq_run T (Block.seq_run A (Block.seq_run G H))⟩

private def windowMove : Block 12 :=
  Block.atom fun _ j => if j=0 then .pop else if j=3 then .push true else .keep

private theorem windowMove_runs (b : Bool) (xs : Word) (i : Nat) (p : SeenWindow) :
    windowMove.Run (windowRegs (b::xs) i p) 2 (windowRegs xs (i+1) p) := by
  have A := Block.atom_run (k:=12) (fun _ j => if j=0 then .pop else if j=3 then .push true else .keep)
    (windowRegs (b::xs) i p)
  have e : update (fun j => if j=0 then .pop else if j=3 then .push true else .keep)
      (windowRegs (b::xs) i p) = windowRegs xs (i+1) p := by
    funext j; fin_cases j <;> rfl
  exact e ▸ A

private def windowStep : Block 12 :=
  (Block.test (yesAt 0) stampWindow Block.skip).seq windowMove

def windowScan : Block 12 := Block.loop (nonempty 0) windowStep

theorem windowStep_runs (xs : Word) (b : Bool) (i U : Nat) (p : SeenWindow)
    (cap : i ≤ U) (h : oldWindowBound p U) :
    ∃ t ≤ 15*U+14, windowStep.Run (windowRegs (b::xs) i p) t
      (windowRegs xs (i+1) (updateWindow p i b)) := by
  have ff : yesAt (0 : Bank 12) (tops (windowRegs (b::xs) i p)) = b := by cases b <;> rfl
  cases b with
  | false => exact ⟨4,by omega,Block.seq_run (Block.test_no ff (Block.skip_run _))
      (windowMove_runs false xs i p)⟩
  | true =>
    obtain ⟨t,ht,A⟩ := stampWindow_runs (true::xs) i U p cap h
    exact ⟨t+1+2,by omega,Block.seq_run (Block.test_yes ff A)
      (windowMove_runs true xs i (updateWindow p i true))⟩

/-- Materialize the exact first and last true positions in one pass
over the checked forward membership tape. -/
theorem windowScan_runs (xs : Word) (i U : Nat) (p : SeenWindow)
    (c : i+xs.length ≤ U) (h : oldWindowBound p U) :
    ∃ t ≤ (15*U+15)*xs.length+1, windowScan.Run (windowRegs xs i p) t
      (windowRegs [] (i+xs.length) (scanWindow p i xs)) := by
  induction xs generalizing p i with
  | nil =>
    have stop : nonempty (0 : Bank 12) (tops (windowRegs [] i p)) = false := rfl
    exact ⟨1,by simp,by
      simpa only [List.length_nil,Nat.add_zero,scanWindow] using
        (show windowScan.Run (windowRegs [] i p) 1 (windowRegs [] i p) from Block.loop_done stop)⟩
  | cons b qs ih =>
    have cc : i ≤ U := by simp only [List.length_cons] at c; omega
    obtain ⟨t,ht,A⟩ := windowStep_runs qs b i U p cc h
    obtain ⟨r,hr,R⟩ := ih (i+1) (updateWindow p i b) (by simp only [List.length_cons] at c; omega)
      (updateWindow_bound p i U b h cc)
    have go : nonempty (0 : Bank 12) (tops (windowRegs (b::qs) i p)) = true := rfl
    refine ⟨t+r+1,by rw [List.length_cons,Nat.mul_succ]; omega,?_⟩
    rw [show i+(b::qs).length = i+1+qs.length by simp only [List.length_cons]; omega,scanWindow]
    exact Block.loop_step go A R

inductive WindowExact (I : Nat → Prop) : SeenWindow → Prop
  | empty (absent : ∀ i, ¬ I i) : WindowExact I none
  | some (a b : Nat) (first : I a) (last : I b) (range : ∀ i, I i → a ≤ i ∧ i ≤ b) :
    WindowExact I (.some (a,b))

private theorem WindowExact.congr {I J : Nat → Prop} {p : SeenWindow}
    (h : WindowExact I p) (e : ∀ i, I i ↔ J i) : WindowExact J p := by
  cases h with
  | empty absence => exact .empty (fun i hi => absence i ((e i).mpr hi))
  | some a b first last range =>
    exact .some a b ((e a).mp first) ((e b).mp last) (fun i hi => range i ((e i).mpr hi))

private theorem updateWindow_exact {I : Nat → Prop} {p : SeenWindow} (r : WindowExact I p)
    (i : Nat) (b : Bool) (hi : ∀ j, I j → j ≤ i) :
    WindowExact (fun j => I j ∨ (b=true ∧ j=i)) (updateWindow p i b) := by
  cases b with
  | false =>
    change WindowExact (fun j => I j ∨ (false=true ∧ j=i)) p
    exact r.congr (by intro j; simp)
  | true =>
    cases r with
    | empty absent =>
      refine .some i i (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_
      intro j h
      rcases h with orig | new
      · exact (absent j orig).elim
      · rw [new.2]
        exact ⟨le_rfl,le_rfl⟩
    | some a b first last range =>
      refine .some a i (Or.inl first) (Or.inr ⟨rfl,rfl⟩) ?_
      intro j h
      rcases h with orig | new
      · exact ⟨(range j orig).1,hi j orig⟩
      · rw [new.2]
        exact ⟨hi a first,le_rfl⟩

def hitOrdinals (i : Nat) : Word → List Nat
  | [] => []
  | b::bs => if b then i::hitOrdinals (i+1) bs else hitOrdinals (i+1) bs

theorem scanWindow_exact (xs : Word) (i : Nat) (p : SeenWindow) (I : Nat → Prop)
    (prior : WindowExact I p) (before : ∀ j, I j → j ≤ i) :
    WindowExact (fun j => I j ∨ j ∈ hitOrdinals i xs) (scanWindow p i xs) := by
  induction xs generalizing i p I with
  | nil => exact prior.congr (by intro j; simp [hitOrdinals])
  | cons b xs ih =>
    let J := fun j => I j ∨ (b=true ∧ j=i)
    have before' : ∀ j, J j → j ≤ i+1 := by
      intro j h
      rcases h with old | new
      · exact (before j old).trans (Nat.le_succ _)
      · rw [new.2]
        exact Nat.le_succ _
    have A := ih (i+1) (updateWindow p i b) J (updateWindow_exact prior i b before) before'
    apply A.congr
    intro j
    cases b <;> simp [J,hitOrdinals,or_assoc]

#print axioms windowScan_runs
#print axioms scanWindow_exact

end WidthPaper.ReductionComplete.Normalize

