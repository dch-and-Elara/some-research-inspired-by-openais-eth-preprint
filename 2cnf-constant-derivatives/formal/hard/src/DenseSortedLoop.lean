import DenseSortedInsert

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

private theorem payload_nonempty (x : Nat) : StackHeader.payload x ≠ [] := by
  intro e
  have h := StackCanonical.payload_canonical x
  rw [e] at h
  contradiction

theorem numericKeys_cons (x : Nat) (xs : List Nat) :
    numericKeys (x::xs) = StackLookup.field (StackHeader.payload x) ++ numericKeys xs := rfl

theorem field_length (w : Word) : (StackLookup.field w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b tail ih =>
    simp only [StackLookup.field,List.length_cons,ih]
    omega

private abbrev insertionLoop : Block 12 := Block.loop live insertStep
private abbrev insertionEnd : Block 12 := (Block.test (nonempty 3) emitQuery Block.skip).seq (move 13 0)

private theorem end_empty (outside : Store 12) (pending acc : Word) :
    insertionEnd.Run (insertStore outside pending [] [] acc) (3*acc.length+3)
      (insertStore outside (acc.reverse++pending) [] [] []) := by
  let s := insertStore outside pending [] [] acc
  have test := Block.test_no (cond:=nonempty 3) (yes:=emitQuery) (by rfl : nonempty 3 (tops s) = false)
    (Block.skip_run s)
  have r := move_run (k:=12) 13 0 (by decide) s
  change (move (k:=12) 13 0).Run s (3*acc.length+1) (put (put s 13 []) 0 (acc.reverse++pending)) at r
  have e : put (put s 13 []) 0 (acc.reverse++pending) =
      insertStore outside (acc.reverse++pending) [] [] [] := by
    funext j
    fin_cases j <;> rfl
  rw [e] at r
  have rr := Block.seq_run test r
  have t : 2+(3*acc.length+1) = 3*acc.length+3 := by omega
  rwa [t] at rr

private theorem end_pending (outside : Store 12) (key : Nat) (acc : Word) :
    insertionEnd.Run (insertStore outside [] (StackHeader.payload key) [] acc)
      (2*(StackHeader.payload key).length+3+
        (3*((StackLookup.field (StackHeader.payload key)).reverse++acc).length+1))
      (insertStore outside (acc.reverse++numericKeys [key]) [] [] []) := by
  let a := StackHeader.payload key
  let s := insertStore outside [] a [] acc
  let buf := (StackLookup.field a).reverse++acc
  let mid := insertStore outside [] [] [] buf
  have wr := emitKeyAt_runs (3 : Bank 12) 13 2 (by decide) (by decide) (by decide) s
  have e : put (put s 3 []) 13 ((StackLookup.field (s 3)).reverse++s 13) = mid := by
    funext j
    fin_cases j <;> rfl
  rw [e] at wr
  have yes : nonempty 3 (tops s) = true := by
    change (a.head?).isSome = true
    cases eq : a with
    | nil => exact False.elim (payload_nonempty key eq)
    | cons d ds => rfl
  have go := Block.test_yes (cond:=nonempty 3) (no:=Block.skip) yes wr
  have r := move_run (k:=12) 13 0 (by decide) mid
  change (move (k:=12) 13 0).Run mid (3*buf.length+1) (put (put mid 13 []) 0 (buf.reverse++[])) at r
  have f : put (put mid 13 []) 0 (buf.reverse++[]) =
      insertStore outside (acc.reverse++numericKeys [key]) [] [] [] := by
    have eq : buf.reverse++[] = acc.reverse++numericKeys [key] := by
      simp [buf,numericKeys,a]
    rw [eq]
    funext j
    fin_cases j <;> rfl
  rw [f] at r
  have joined := Block.seq_run go r
  change insertionEnd.Run s ((2*a.length+2+1)+(3*buf.length+1)) _ at joined
  exact joined

/-- The physical insertion keeps every outside bank and writes the complete
prefix followed by one duplicate-free insertion into the pending suffix. -/
theorem insertion_phases (outside : Store 12) (key : Nat) (xs : List Nat) (acc : Word)
    (U : Nat) (qcap : (StackHeader.payload key).length ≤ U)
    (cap : ∀ x ∈ xs, (StackHeader.payload x).length ≤ U) :
    ∃ u v mid, u+v ≤ (24*U+40)*(xs.length+1)+3*acc.length ∧
      insertionLoop.Run (insertStore outside (numericKeys xs) (StackHeader.payload key) [] acc) u mid ∧
      insertionEnd.Run mid v
        (insertStore outside (acc.reverse++numericKeys (insertUnique key xs)) [] [] []) := by
  induction xs generalizing acc with
  | nil =>
    refine ⟨1,_,_,?_,Block.loop_done rfl,end_pending outside key acc⟩
    simp only [List.length_nil,Nat.zero_add,Nat.mul_one,List.length_append,List.length_reverse,field_length]
    omega
  | cons x xs ih =>
    let a := StackHeader.payload key
    let b := StackHeader.payload x
    let entry := (StackLookup.field b).reverse
    let own := (StackLookup.field a).reverse
    let s := insertStore outside (numericKeys (x::xs)) a [] acc
    have more : live (tops s) = true := by
      have hn : (s 0).isEmpty = false := by
        change (numericKeys (x::xs)).isEmpty = false
        rw [numericKeys_cons]
        cases StackHeader.payload x <;> rfl
      have hq : (s 3).isEmpty = false := by
        cases e : a with
        | nil => exact False.elim (payload_nonempty key e)
        | cons c cs => change a.isEmpty = false; rw [e]; rfl
      unfold live tops
      cases h : s 0 <;> cases k : s 3 <;> simp_all
    obtain ⟨k,hk,step⟩ := insertStep_runs outside key x xs acc
    have bx : b.length ≤ U := cap x (by simp)
    have qc : a.length ≤ U := qcap
    have kc : k ≤ 3*a.length+11*b.length+26 := hk
    have ec : entry.length = 2*b.length+1 := by simp only [entry,List.length_reverse,field_length]
    have oc : own.length = 2*a.length+1 := by simp only [own,List.length_reverse,field_length]
    by_cases h : x < key
    · simp only [if_pos h] at step
      obtain ⟨u,v,m,bound,go,finish⟩ := ih (entry++acc)
        (fun y hy => cap y (by simp [hy]))
      refine ⟨k+u+1,v,m,?_,Block.loop_step more step go,?_⟩
      · simp only [List.length_cons,Nat.mul_add,Nat.mul_one,List.length_append] at bound ⊢
        omega
      · simpa only [insertUnique,if_pos h,numericKeys_cons,entry,b,List.reverse_append,
          List.reverse_reverse,List.append_assoc] using finish
    · simp only [if_neg h] at step
      let pendingRev := entry ++ (if key < x then own++acc else acc)
      let m := insertStore outside (numericKeys xs) [] [] pendingRev
      have stop : live (tops m) = false := by
        simp [live,tops,m,insertStore]
      have go := Block.loop_step (cond:=live) (B:=insertStep) more step (Block.loop_done stop)
      refine ⟨k+1+1,3*pendingRev.length+3,m,?_,go,?_⟩
      · have z : pendingRev.length ≤ entry.length+own.length+acc.length := by
          by_cases he : key < x <;> simp [pendingRev,he,Nat.add_assoc]
        have mul : 24*U+40 ≤ (24*U+40)*(xs.length+1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
        omega
      · have endRun := end_empty outside (numericKeys xs) pendingRev
        by_cases he : key < x <;>
          simpa only [m,pendingRev,insertUnique,if_neg h,he,if_true,if_false,numericKeys_cons,
            entry,own,a,b,List.reverse_append,List.reverse_reverse,List.append_assoc] using endRun

theorem insertLoaded_runs (outside : Store 12) (key : Nat) (xs : List Nat) (U : Nat)
    (qcap : (StackHeader.payload key).length ≤ U)
    (cap : ∀ x ∈ xs, (StackHeader.payload x).length ≤ U) :
    ∃ t ≤ (24*U+40)*(xs.length+1),
      insertLoaded.Run (insertStore outside (numericKeys xs) (StackHeader.payload key) [] []) t
        (insertStore outside (numericKeys (insertUnique key xs)) [] [] []) := by
  obtain ⟨u,v,m,lim,go,finish⟩ := insertion_phases outside key xs [] U qcap cap
  exact ⟨u+v,by simpa using lim,by simpa only [List.reverse_nil,List.nil_append] using Block.seq_run go finish⟩

#print axioms insertLoaded_runs

end WidthPaper.ReductionComplete.Normalize

