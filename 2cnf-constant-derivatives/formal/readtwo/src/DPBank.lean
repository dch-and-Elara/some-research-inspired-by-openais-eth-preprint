import EventCode

set_option exponentiation.threshold 300
set_option maxRecDepth 5000

namespace WidthPaper.ReadTwo.Complete

open StackPriceColumns

set_option autoImplicit false

abbrev Limit := keyLimit
abbrev KeyIndex := Fin (Limit+1)
abbrev Reg := Fin (3*(Limit+1)+2)

def index (lane : Fin 3) (key : KeyIndex) : Reg :=
  ⟨2+3*key.val+lane.val, by have := key.isLt; have := lane.isLt; omega⟩

def bank {α : Type} (input output : α) (a : Fin 3 → KeyIndex → α) (r : Reg) : α :=
  if r.val = 0 then input else if r.val = 1 then output else
    a ⟨(r.val-2)%3,by omega⟩ ⟨(r.val-2)/3,by have := r.isLt; omega⟩

@[simp] theorem at_bank {α : Type} (i o : α) (rows : Fin 3 → KeyIndex → α)
    (lane : Fin 3) (j : KeyIndex) : bank i o rows (index lane j) = rows lane j := by
  have h0 : 2+3*j.val+lane.val ≠ 0 := by omega
  have h1 : 2+3*j.val+lane.val ≠ 1 := by omega
  have hl : (⟨(2+3*j.val+lane.val-2)%3,by omega⟩ : Fin 3) = lane := by
    apply Fin.ext
    have := lane.isLt
    change (2+3*j.val+lane.val-2)%3 = lane.val
    omega
  have hj : (⟨(2+3*j.val+lane.val-2)/3,by have := j.isLt; have := lane.isLt; omega⟩ :
      KeyIndex) = j := by
    apply Fin.ext
    have := lane.isLt
    change (2+3*j.val+lane.val-2)/3 = j.val
    omega
  simp only [bank,index,h0,h1,if_false,hl,hj]

theorem register_ext {α : Type} {f g : Reg → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h : ∀ lane j, f (index lane j) = g (index lane j)) : f = g := by
  funext r
  by_cases z : r.val = 0
  · have hr : r = 0 := Fin.ext (by simpa using z)
    exact hr ▸ h0
  by_cases z' : r.val = 1
  · have hr : r = 1 := Fin.ext (by simpa using z')
    exact hr ▸ h1
  let lane : Fin 3 := ⟨(r.val-2)%3,by omega⟩
  let key : KeyIndex := ⟨(r.val-2)/3,by have := r.isLt; omega⟩
  have eq : index lane key = r := by
    apply Fin.ext
    change 2+3*((r.val-2)/3)+(r.val-2)%3 = r.val
    omega
  exact eq ▸ h lane key

def lanes {α : Type} (old lag new : KeyIndex → α) : Fin 3 → KeyIndex → α :=
  ![old,lag,new]

def banks {α : Type} (i o : α) (old lag new : KeyIndex → α) : Reg → α :=
  bank i o (lanes old lag new)

def dataFrame (i o : Word) (rows : Reg → Word) : Reg → Word :=
  fun j => if j.val = 0 then i else if j.val = 1 then o else rows j

theorem dataFrame_banks (i o i' o' : Word) (a b c : KeyIndex → Word) :
    dataFrame i o (banks i' o' a b c) = banks i o a b c := by
  funext j
  simp only [dataFrame,banks,bank]
  split <;> simp_all

theorem apply_banks (i o : Word) (a b : StackOp)
    (old lag new : KeyIndex → Word) (ops₀ ops₁ ops₂ : KeyIndex → StackOp) :
    (fun j => (banks a b ops₀ ops₁ ops₂ j).apply (banks i o old lag new j)) =
    banks (a.apply i) (b.apply o) (fun j => (ops₀ j).apply (old j))
      (fun j => (ops₁ j).apply (lag j)) (fun j => (ops₂ j).apply (new j)) := by
  apply register_ext
  · rfl
  · rfl
  · intro lane j
    simp only [banks,at_bank]
    fin_cases lane <;> rfl

def readLane (top : Reg → Option Bool) (lane : Fin 3) : Column Limit :=
  fun j => (top (index lane j)).getD false

def cycleAction (e : Event) (q : Fin 2) (top : Reg → Option Bool) :
    Option (Fin 2 × (Reg → StackOp)) :=
  if q.val = 0 then
    if (top (index 0 0)).isNone then some (1,fun _ => .keep)
    else some (0,banks .keep .keep (fun _ => .pop) (fun j => .push (readLane top 0 j))
      (fun j => .push (update e (readLane top 0) (readLane top 1) j)))
  else if (top (index 2 0)).isNone then none
  else some (1,banks .keep .keep (fun j => .push (readLane top 2 j)) (fun _ => .pop) (fun _ => .pop))

theorem cycleAction_eq (e : Event) (q : Fin 2) (top : Reg → Option Bool) :
    (eventCycle Limit (update e)).action q top = cycleAction e q top := by
  by_cases qe : q.val = 0
  · have oldAction : (StackPriceColumns.machine Limit (update e)).action (0 : Fin 1) top =
        (if (top (index 0 0)).isNone then none else
          some ((0 : Fin 1),banks StackOp.keep StackOp.keep (fun _ => StackOp.pop)
            (fun j => StackOp.push (readLane top 0 j))
            (fun j => StackOp.push (update e (readLane top 0) (readLane top 1) j)))) := rfl
    unfold eventCycle cycleAction
    simp only [qe,if_true,oldAction]
    cases (top (index 0 0)).isNone <;> rfl
  · have restoreAction : (restore Limit).action (0 : Fin 1) top =
        (if (top (index 2 0)).isNone then none else
          some ((0 : Fin 1),banks StackOp.keep StackOp.keep (fun j => StackOp.push (readLane top 2 j))
            (fun _ => StackOp.pop) (fun _ => StackOp.pop))) := rfl
    unfold eventCycle cycleAction
    simp only [qe,if_false,restoreAction]
    by_cases h : (top (index 2 0)).isNone = true
    · simp only [if_pos h,Option.map_none]
    · simp only [if_neg h,Option.map_some]
theorem action_ignore_io (e : Event) (q : Fin 2) (i o : Word) (regs : Reg → Word) :
    (eventCycle Limit (update e)).action q (fun j => (dataFrame i o regs j).head?) =
      (eventCycle Limit (update e)).action q (fun j => (regs j).head?) := by
  have idx : ∀ l j, dataFrame i o regs (index l j) = regs (index l j) := by
    intro l j
    have h₀ : (index l j).val ≠ 0 := by simp [index]
    have h₁ : (index l j).val ≠ 1 := by simp [index]; omega
    simp [dataFrame,h₀,h₁]
  have lanesEq : ∀ lane, readLane (fun j => (dataFrame i o regs j).head?) lane =
      readLane (fun j => (regs j).head?) lane := by
    intro lane
    funext j
    simp only [readLane,idx]
  rw [cycleAction_eq,cycleAction_eq]
  unfold cycleAction
  simp only [idx,readLane]
  have hu : update e (readLane (fun j => (dataFrame i o regs j).head?) 0)
      (readLane (fun j => (dataFrame i o regs j).head?) 1) =
      update e (readLane (fun j => (regs j).head?) 0) (readLane (fun j => (regs j).head?) 1) :=
    congrArg₂ (update e) (lanesEq 0) (lanesEq 1)
  exact congrArg (fun v : Column Limit => if q.val = 0 then
      if (regs (index 0 0)).head?.isNone then some ((1 : Fin 2),fun _ : Reg => StackOp.keep)
      else some (0,banks StackOp.keep StackOp.keep (fun _ => StackOp.pop)
        (fun j => StackOp.push ((regs (index 0 j)).head?.getD false)) (fun j => StackOp.push (v j)))
    else if (regs (index 2 0)).head?.isNone then none else
      some (1,banks StackOp.keep StackOp.keep (fun j => StackOp.push ((regs (index 2 j)).head?.getD false))
        (fun _ => StackOp.pop) (fun _ => StackOp.pop))) hu

theorem event_action_keeps_io {e : Event} {q p : Fin 2} {top : Reg → Option Bool}
    {op : Reg → StackOp} (h : (eventCycle Limit (update e)).action q top = some (p,op)) :
    op 0 = .keep ∧ op 1 = .keep := by
  rw [cycleAction_eq] at h
  unfold cycleAction at h
  split at h <;> split at h
  all_goals first | contradiction | obtain ⟨_,rfl⟩ := Option.some.inj h; exact ⟨rfl,rfl⟩
theorem apply_dataFrame (i o : Word) (regs : Reg → Word) (op : Reg → StackOp)
    (h0 : op 0 = .keep) (h1 : op 1 = .keep) :
    (fun j => (op j).apply (dataFrame i o regs j)) =
      dataFrame i o (fun j => (op j).apply (regs j)) := by
  funext j
  by_cases jz : j.val = 0
  · have hj : j = 0 := Fin.ext (by simpa using jz)
    subst j
    simp [dataFrame,h0,StackOp.apply]
  by_cases jo : j.val = 1
  · have hj : j = 1 := Fin.ext (by simpa using jo)
    subst j
    simp [dataFrame,h1,StackOp.apply]
  simp [dataFrame,jz,jo]

#print axioms action_ignore_io
#print axioms event_action_keeps_io
end WidthPaper.ReadTwo.Complete
