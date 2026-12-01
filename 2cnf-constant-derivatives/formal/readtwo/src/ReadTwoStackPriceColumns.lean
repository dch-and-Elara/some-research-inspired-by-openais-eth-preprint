import ReadTwoStackDP
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.BinaryRec

set_option exponentiation.threshold 300
set_option maxRecDepth 4000

namespace WidthPaper.ReadTwo.StackPriceColumns

/-- There is one bank position per finite DP key. A column stores, at a
given budget, whether every key is affordable. -/
abbrev Column (k : Nat) := Fin (k+1) → Bool

private abbrev Reg (k : Nat) := Fin (3*(k+1)+2)

private def register {k : Nat} (lane : Fin 3) (key : Fin (k+1)) : Reg k :=
  ⟨2+3*key.val+lane.val, by have := key.isLt; have := lane.isLt; omega⟩

private def bank {α : Type} (input output : α) (a : Fin 3 → Fin (k+1) → α) (r : Reg k) : α :=
  if r.val = 0 then input else if r.val = 1 then output else
    a ⟨(r.val-2)%3,by omega⟩ ⟨(r.val-2)/3,by have := r.isLt; omega⟩

@[simp] private theorem bank_register {α : Type} {k : Nat}
    (i o : α) (rows : Fin 3 → Fin (k+1) → α) (lane : Fin 3) (key : Fin (k+1)) :
    bank i o rows (register lane key) = rows lane key := by
  have h0 : 2+3*key.val+lane.val ≠ 0 := by omega
  have h1 : 2+3*key.val+lane.val ≠ 1 := by omega
  have hLane : (⟨(2+3*key.val+lane.val-2)%3,by omega⟩ : Fin 3) = lane := by
    apply Fin.ext
    have := lane.isLt
    change (2+3*key.val+lane.val-2)%3 = lane.val
    omega
  have hKey : (⟨(2+3*key.val+lane.val-2)/3,by have := key.isLt; have := lane.isLt; omega⟩ :
      Fin (k+1)) = key := by
    apply Fin.ext
    have := lane.isLt
    change (2+3*key.val+lane.val-2)/3 = key.val
    omega
  simp only [bank,register,h0,h1,if_false,hLane,hKey]

private theorem register_ext {α : Type} {k : Nat} {f g : Reg k → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h : ∀ (lane : Fin 3) (key : Fin (k+1)), f (register lane key) = g (register lane key)) :
    f = g := by
  funext r
  by_cases i0 : r.val = 0
  · have hr : r = 0 := Fin.ext (by simpa using i0)
    exact hr ▸ h0
  by_cases i1 : r.val = 1
  · have hr : r = 1 := Fin.ext (by simpa using i1)
    exact hr ▸ h1
  let lane : Fin 3 := ⟨(r.val-2)%3,by omega⟩
  let key : Fin (k+1) := ⟨(r.val-2)/3,by have := r.isLt; omega⟩
  have eq : register lane key = r := by
    apply Fin.ext
    change 2+3*((r.val-2)/3)+(r.val-2)%3 = r.val
    omega
  exact eq ▸ h lane key

private def lanes {α : Type} {k : Nat} (old lag new : Fin (k+1) → α) :
    Fin 3 → Fin (k+1) → α := ![old,lag,new]

/-- The fixed transition table can read an old column and its predecessor
in parallel. One step writes a new column and retains the old column as
the next predecessor. Every write is a single push. -/
def machine (k : Nat) (update : Column k → Column k → Column k) : Machine where
  work := 3*(k+1)
  states := 1
  start := 0
  action _ top :=
    if (top (register 0 (0 : Fin (k+1)))).isNone then none
    else
      let current := fun j => (top (register 0 j)).getD false
      let previous := fun j => (top (register 1 j)).getD false
      some (0,bank .keep .keep (lanes (fun _ => .pop) (fun j => .push (current j))
        (fun j => .push (update current previous j))))

def frame (k : Nat) (update : Column k → Column k → Column k)
    (old lag new : Fin (k+1) → Word) : Frame (machine k update) :=
  ⟨(0 : Fin 1),bank [] [] (lanes old lag new)⟩

private theorem column_step {k : Nat} (update : Column k → Column k → Column k)
    (c prev : Column k) (old lag new : Fin (k+1) → Word) :
    StackSteps (machine k update)
      (frame k update (fun j => c j :: old j) (fun j => prev j :: lag j) new) 1
      (frame k update old (fun j => c j :: prev j :: lag j) (fun j => update c prev j :: new j)) := by
  let st := bank [] [] (lanes (fun j => c j :: old j) (fun j => prev j :: lag j) new)
  let op := bank StackOp.keep StackOp.keep
    (lanes (fun _ => .pop) (fun j => .push (c j)) (fun j => .push (update c prev j)))
  have current : (fun j => (st (register 0 j)).head?.getD false) = c := by
    funext j
    simp only [st,bank_register]
    rfl
  have previous : (fun j => (st (register 1 j)).head?.getD false) = prev := by
    funext j
    simp only [st,bank_register]
    rfl
  have hn : (st (register 0 (0 : Fin (k+1)))).head?.isNone = false := by
    simp only [st,bank_register]
    rfl
  have ha : (machine k update).action (0 : Fin 1) (fun j => (st j).head?) =
      some ((0 : Fin 1),op) := by
    simp only [machine,hn,Bool.false_eq_true,if_false,op]
    exact congrArg₂ (fun curr prior : Column k =>
      some ((0 : Fin 1), bank StackOp.keep StackOp.keep
        (lanes (fun _ => StackOp.pop) (fun j => StackOp.push (curr j))
          (fun j => StackOp.push (update curr prior j))))) current previous
  apply StackSteps.cons ha
  have hs : (fun j => (op j).apply (st j)) =
      bank [] [] (lanes old (fun j => c j :: prev j :: lag j) (fun j => update c prev j :: new j)) := by
    apply register_ext
    · rfl
    · rfl
    · intro lane key
      simp only [op,st,bank_register]
      fin_cases lane <;> rfl
  exact (congrArg (fun regs : Reg k → Word => (⟨(0 : Fin 1),regs⟩ : Frame (machine k update))) hs).symm ▸
    StackSteps.nil _

def sweep {k : Nat} (update : Column k → Column k → Column k) (prev : Column k) :
    List (Column k) → List (Column k)
  | [] => []
  | c :: cs => update c prev :: sweep update c cs

/-- In increasing budget order, consume the old columns and build the
new columns in reverse. Each budget column takes one physical step. -/
theorem scan_columns {k : Nat} (update : Column k → Column k → Column k)
    (cs : List (Column k)) (prev : Column k) (lag new : Fin (k+1) → Word) :
    StackSteps (machine k update)
      (frame k update (fun j => cs.map (· j)) (fun j => prev j :: lag j) new) cs.length
      (frame k update (fun _ => []) (fun j => (cs.map (· j)).reverse ++ prev j :: lag j)
        (fun j => ((sweep update prev cs).map (· j)).reverse ++ new j)) := by
  induction cs generalizing prev lag new with
  | nil => exact StackSteps.nil _
  | cons c cs ih =>
    have h := column_step update c prev (fun j => cs.map (· j)) lag new
    have hr := h.trans (ih c (fun j => prev j :: lag j) (fun j => update c prev j :: new j))
    simpa only [sweep,List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,Nat.add_comm] using hr

#print axioms scan_columns

end WidthPaper.ReadTwo.StackPriceColumns


namespace WidthPaper.ReadTwo.StackPriceColumns

def keyLimit : Nat := 2^257-1

/-- Fixed numbering of the same key type used by executableRun. -/
def keyAt (i : Fin (keyLimit+1)) : Key :=
  (((Finset.univ : Finset (Fin 256)).filter (fun j => i.val.testBit (j.val+1))).image StackKey.tableAt,
    i.val.testBit 0)

private theorem keyAt_mem (i : Fin (keyLimit+1)) (j : Fin 256) :
    StackKey.tableAt j ∈ (keyAt i).1 ↔ i.val.testBit (j.val+1) = true := by
  simp only [keyAt,Finset.mem_image]
  constructor
  · rintro ⟨k,h,hk⟩
    obtain rfl := StackKey.tableAt_injective hk
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,rfl⟩

private def pack : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (pack n (fun j => f (j+1)))

private theorem pack_lt (n : Nat) (f : Nat → Bool) : pack n f < 2^n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change Nat.bit (f 0) (pack n (fun j => f (j+1))) < 2^n*2
    calc
      _ < Nat.bit false (2^n) := Nat.bit_lt_bit _ _ (ih (fun j => f (j+1)))
      _ = _ := by
        change 2 * 2^n = 2^n*2
        exact Nat.mul_comm _ _

private theorem pack_bit (n : Nat) (f : Nat → Bool) (j : Nat) (hj : j < n) :
    (pack n f).testBit j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact Nat.testBit_bit_zero (f 0) _
    | succ j =>
      rw [pack,Nat.testBit_bit_succ]
      exact ih _ j (by omega)

theorem keyAt_surjective : Function.Surjective keyAt := by
  intro target
  let f := fun j : Nat =>
    if j = 0 then target.2
    else if h : j-1 < 256 then decide (StackKey.tableAt ⟨j-1,h⟩ ∈ target.1) else false
  have hk : keyLimit+1 = 2^257 := by
    unfold keyLimit
    have hp : 0 < (2 : Nat)^257 := pow_pos (by decide) _
    omega
  let a : Fin (keyLimit+1) := ⟨pack 257 f, hk.symm ▸ pack_lt 257 f⟩
  refine ⟨a, Prod.ext ?_ ?_⟩
  · ext tab
    obtain ⟨j,rfl⟩ := StackKey.tableAt_surjective tab
    rw [keyAt_mem]
    change (pack 257 f).testBit (j.val+1) = true ↔ _
    have hj : j.val+1 < 257 := by have := j.isLt; omega
    rw [pack_bit _ _ _ hj]
    simp [f,j.isLt]
  · change (pack 257 f).testBit 0 = target.2
    rw [pack_bit _ _ _ (by decide)]
    simp [f]

def affordableBit (xs : Frontier) (budget : Nat) (key : Key) : Bool :=
  xs.any fun p => decide (p.1 = key ∧ p.2 ≤ budget)

private theorem affordableBit_spec (xs : Frontier) (budget : Nat) (key : Key) :
    affordableBit xs budget key = true ↔ Affordable xs key budget := by
  simp only [affordableBit,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨key',c⟩,h,he,hc⟩
    cases he
    exact ⟨c,h,hc⟩
  · rintro ⟨c,h,hc⟩
    exact ⟨(key,c),h,rfl,hc⟩

def column (xs : Frontier) (budget : Nat) : Column keyLimit :=
  fun j => affordableBit xs budget (keyAt j)

def predecessor (xs : Frontier) : Nat → Column keyLimit
  | 0 => fun _ => false
  | n+1 => column xs n

def update (e : Event) (curr prev : Column keyLimit) : Column keyLimit := fun i =>
  (List.finRange (keyLimit+1)).any fun j =>
    let ts := executableTransitions e (keyAt j)
    (curr j && ts.contains (keyAt i,0)) || (prev j && ts.contains (keyAt i,1))

theorem update_eq (e : Event) (xs : Frontier) (budget : Nat) :
    update e (column xs budget) (predecessor xs budget) =
      column (executableCompress (executableExpand e xs)) budget := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [show column (executableCompress (executableExpand e xs)) budget i =
      affordableBit (executableCompress (executableExpand e xs)) budget (keyAt i) from rfl,
    affordableBit_spec,executable_affordable_compress,executableExpand_eq,affordable_expand]
  simp only [update,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    executableTransitions_eq,column,affordableBit_spec]
  constructor
  · rintro ⟨j,_,⟨h,htr⟩ | ⟨h,htr⟩⟩
    · exact ⟨keyAt j,0,htr,Nat.zero_le _,by simpa using h⟩
    · cases budget with
      | zero => exact Bool.noConfusion h
      | succ b => exact ⟨keyAt j,1,htr,by omega, (affordableBit_spec xs b (keyAt j)).mp h⟩
  · rintro ⟨src,δ,htr,hδ,hx⟩
    obtain ⟨j,rfl⟩ := keyAt_surjective src
    have hsmall : δ ≤ 1 := by
      cases e <;> simp only [transitions,List.mem_cons,List.not_mem_nil,or_false,
        Prod.mk.injEq] at htr <;> grind
    refine ⟨j,List.mem_finRange _,?_⟩
    by_cases hz : δ = 0
    · subst δ
      exact Or.inl ⟨by simpa using hx,htr⟩
    · have h1 : δ = 1 := by omega
      subst δ
      cases budget with
      | zero => omega
      | succ b => exact Or.inr ⟨(affordableBit_spec xs b (keyAt j)).mpr hx,htr⟩

private theorem sweep_budgets (e : Event) (xs : Frontier) (start count : Nat) :
    sweep (update e) (predecessor xs start)
      ((List.range' start count).map (column xs)) =
    (List.range' start count).map (column (executableCompress (executableExpand e xs))) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_succ]
    simp only [List.map_cons,sweep,update_eq]
    exact congrArg (List.cons _) (ih (start+1))

/-- Actual simultaneous read and write of every compressed affordability
column for one concrete event of the existing DP. The number of physical
steps is exactly the number of budget columns. -/
theorem event_steps (e : Event) (xs : Frontier) (count : Nat)
    (lag new : Fin (keyLimit+1) → Word) :
    let old := (List.range' 0 count).map (column xs)
    let next := (List.range' 0 count).map (column (executableCompress (executableExpand e xs)))
    StackSteps (machine keyLimit (update e))
      (frame keyLimit (update e) (fun j => old.map (· j)) (fun j => false::lag j) new) count
      (frame keyLimit (update e) (fun _ => [])
        (fun j => (old.map (· j)).reverse ++ false::lag j)
        (fun j => (next.map (· j)).reverse ++ new j)) := by
  have hr := scan_columns (update e) ((List.range' 0 count).map (column xs))
    (predecessor xs 0) lag new
  simpa only [List.length_map,List.length_range',sweep_budgets] using hr

#print axioms keyAt_surjective
#print axioms update_eq
#print axioms event_steps

end WidthPaper.ReadTwo.StackPriceColumns


namespace WidthPaper.ReadTwo.StackPriceColumns

/-- Restore increasing budget order and discard the one predecessor copy
saved for each processed column. This is a physical push/pop pass. -/
def restore (k : Nat) : Machine where
  work := 3*(k+1)
  states := 1
  start := 0
  action _ top :=
    if (top (register 2 (0 : Fin (k+1)))).isNone then none
    else
      some (0,bank .keep .keep (lanes
        (fun j => .push ((top (register 2 j)).getD false))
        (fun _ => .pop) (fun _ => .pop)))

def restoreFrame (k : Nat) (old lag new : Fin (k+1) → Word) : Frame (restore k) :=
  ⟨(0 : Fin 1),bank [] [] (lanes old lag new)⟩

private theorem restore_one {k : Nat} (c prev : Column k) (old lag new : Fin (k+1) → Word) :
    StackSteps (restore k)
      (restoreFrame k old (fun j => prev j :: lag j) (fun j => c j :: new j)) 1
      (restoreFrame k (fun j => c j :: old j) lag new) := by
  let st := bank [] [] (lanes old (fun j => prev j :: lag j) (fun j => c j :: new j))
  let op := bank StackOp.keep StackOp.keep
    (lanes (fun j => .push (c j)) (fun _ => .pop) (fun _ => .pop))
  have hg : (fun j => (st (register 2 j)).head?.getD false) = c := by
    funext j
    simp only [st,bank_register]
    rfl
  have hn : (st (register 2 (0 : Fin (k+1)))).head?.isNone = false := by
    simp only [st,bank_register]
    rfl
  have ha : (restore k).action (0 : Fin 1) (fun j => (st j).head?) = some ((0 : Fin 1),op) := by
    simp only [restore,hn,Bool.false_eq_true,if_false,op]
    exact congrArg (fun col : Column k => some ((0 : Fin 1),bank StackOp.keep StackOp.keep
      (lanes (fun j => StackOp.push (col j)) (fun _ => StackOp.pop) (fun _ => StackOp.pop)))) hg
  apply StackSteps.cons ha
  have hs : (fun j => (op j).apply (st j)) = bank [] [] (lanes (fun j => c j :: old j) lag new) := by
    apply register_ext
    · rfl
    · rfl
    · intro lane key
      simp only [op,st,bank_register]
      fin_cases lane <;> rfl
  exact (congrArg (fun regs : Reg k → Word => (⟨(0 : Fin 1),regs⟩ : Frame (restore k))) hs).symm ▸
    StackSteps.nil _

theorem restore_columns {k : Nat} (out prev : List (Column k)) (eq : out.length = prev.length)
    (old lag : Fin (k+1) → Word) :
    StackSteps (restore k)
      (restoreFrame k old (fun j => prev.map (· j) ++ lag j) (fun j => out.map (· j)))
      out.length
      (restoreFrame k (fun j => (out.map (· j)).reverse ++ old j) lag (fun _ => [])) := by
  induction out generalizing prev old with
  | nil =>
    have e : prev = [] := List.length_eq_zero_iff.mp eq.symm
    subst prev
    exact StackSteps.nil _
  | cons x xs ih =>
    cases prev with
    | nil => simp at eq
    | cons p ps =>
      have e : xs.length = ps.length := by simpa using eq
      have h := (restore_one x p old (fun j => ps.map (· j) ++ lag j)
        (fun j => xs.map (· j))).trans (ih ps e (fun j => x j :: old j))
      simpa only [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append,Nat.add_comm] using h

#print axioms restore_columns

end WidthPaper.ReadTwo.StackPriceColumns


namespace WidthPaper.ReadTwo.StackPriceColumns

/-- Phase zero computes the next columns and phase one restores their
budget order. Both phases share the same physical registers. -/
def eventCycle (k : Nat) (update : Column k → Column k → Column k) : Machine where
  work := 3*(k+1)
  states := 2
  start := 0
  action q top :=
    if q.val = 0 then
      match (machine k update).action (0 : Fin 1) top with
      | none => some (1,fun _ => .keep)
      | some (_,op) => some (0,op)
    else ((restore k).action (0 : Fin 1) top).map (fun (_,op) => (1,op))

private def cycleScan {k : Nat} {update : Column k → Column k → Column k}
    (f : Frame (machine k update)) : Frame (eventCycle k update) :=
  ⟨(0 : Fin 2),f.stack⟩

private def cycleRestore {k : Nat} (update : Column k → Column k → Column k)
    (f : Frame (restore k)) : Frame (eventCycle k update) :=
  ⟨(1 : Fin 2),f.stack⟩

private theorem liftScan {k : Nat} {update : Column k → Column k → Column k}
    {f g : Frame (machine k update)} {t : Nat} (h : StackSteps (machine k update) f t g) :
    StackSteps (eventCycle k update) (cycleScan f) t (cycleScan g) := by
  induction h with
  | nil => exact StackSteps.nil _
  | @cons f q op g t h _ ih =>
    have hq : f.state = (0 : Fin 1) := by
      apply Fin.ext
      have hb : f.state.val < 1 := f.state.isLt
      change f.state.val = 0
      omega
    have ha : (eventCycle k update).action (cycleScan f).state
        (fun j => ((cycleScan f).stack j).head?) = some ((0 : Fin 2),op) := by
      change (match (machine k update).action (0 : Fin 1) (fun j => (f.stack j).head?) with
        | none => some ((1 : Fin 2),fun _ : Reg k => StackOp.keep)
        | some (_,ops) => some ((0 : Fin 2),ops)) = _
      rw [← hq,h]
    exact StackSteps.cons ha ih

private theorem liftRestore {k : Nat} {update : Column k → Column k → Column k}
    {f g : Frame (restore k)} {t : Nat} (h : StackSteps (restore k) f t g) :
    StackSteps (eventCycle k update) (cycleRestore update f) t (cycleRestore update g) := by
  induction h with
  | nil => exact StackSteps.nil _
  | @cons f q op g t h _ ih =>
    have hq : f.state = (0 : Fin 1) := by
      apply Fin.ext
      have hb : f.state.val < 1 := f.state.isLt
      change f.state.val = 0
      omega
    have ha : (eventCycle k update).action (cycleRestore update f).state
        (fun j => ((cycleRestore update f).stack j).head?) = some ((1 : Fin 2),op) := by
      change ((restore k).action (0 : Fin 1) (fun j => (f.stack j).head?)).map
        (fun (_,ops) => ((1 : Fin 2),ops)) = _
      rw [← hq,h]
      rfl
    exact StackSteps.cons ha ih

private theorem beginRestore {k : Nat} (update : Column k → Column k → Column k)
    (lag new : Fin (k+1) → Word) :
    StackSteps (eventCycle k update)
      (cycleScan (frame k update (fun _ => []) lag new)) 1
      (cycleRestore update (restoreFrame k (fun _ => []) lag new)) := by
  have h : (machine k update).action (0 : Fin 1)
      (fun j => (bank [] [] (lanes (fun _ => []) lag new) j).head?) = none := by
    simp only [machine,bank_register]
    rfl
  have ha : (eventCycle k update).action (0 : Fin 2)
      (fun j => (bank [] [] (lanes (fun _ => []) lag new) j).head?) =
      some ((1 : Fin 2),fun _ : Reg k => StackOp.keep) := by
    change (match (machine k update).action (0 : Fin 1)
      (fun j => (bank [] [] (lanes (fun _ => []) lag new) j).head?) with
      | none => some ((1 : Fin 2),fun _ : Reg k => StackOp.keep)
      | some (_,ops) => some ((0 : Fin 2),ops)) = _
    rw [h]
  exact StackSteps.cons ha (StackSteps.nil _)

def ready (e : Event) (xs : Frontier) (count : Nat) :
    Frame (eventCycle keyLimit (update e)) :=
  cycleScan (frame keyLimit (update e) (fun j => ((List.range count).map (column xs)).map (· j))
    (fun _ => [false]) (fun _ => []))

def completed (e : Event) (xs : Frontier) (count : Nat) :
    Frame (eventCycle keyLimit (update e)) :=
  cycleRestore (update e) (restoreFrame keyLimit
    (fun j => ((List.range count).map (column xs)).map (· j)) (fun _ => [false]) (fun _ => []))

/-- One full physical event phase, including restoration for the next
event. Every resulting budget bit is the same as in the compressed DP. -/
theorem event_cycle_steps (e : Event) (xs : Frontier) (count : Nat) :
    StackSteps (eventCycle keyLimit (update e)) (ready e xs count) (2*count+1)
      (completed e (executableCompress (executableExpand e xs)) count) := by
  let old := (List.range' 0 count).map (column xs)
  let new := (List.range' 0 count).map (column (executableCompress (executableExpand e xs)))
  have hlo : old.reverse.length = count := by simp [old]
  have hln : new.reverse.length = count := by simp [new]
  have hs := liftScan (event_steps e xs count (fun _ => []) (fun _ => []))
  have hswitch := beginRestore (update e) (fun j => (old.map (· j)).reverse ++ [false])
    (fun j => (new.map (· j)).reverse)
  have hrestore := liftRestore (update := update e)
    (restore_columns new.reverse old.reverse (hln.trans hlo.symm) (fun _ => []) (fun _ => [false]))
  simp only [List.map_reverse,List.reverse_reverse,List.append_nil,hln] at hrestore
  simp only [List.append_nil] at hs
  have hr := hs.trans (hswitch.trans hrestore)
  have ht : count+(1+count) = 2*count+1 := by omega
  rw [ht] at hr
  simpa only [ready,completed,List.range_eq_range',old,new,List.append_nil] using hr

#print axioms event_cycle_steps

end WidthPaper.ReadTwo.StackPriceColumns

