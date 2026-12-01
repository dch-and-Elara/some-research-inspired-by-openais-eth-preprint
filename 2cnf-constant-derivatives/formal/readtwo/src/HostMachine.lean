import HostView

namespace WidthPaper.ReadTwo.Complete.HostMachine

open BodyMachine (signedStream signedClause)
set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev Reg (α : Type) := Fin 6 → α
abbrev Label := Fin 98

def label (phase : Fin 3) (pc : Fin 32) : Label :=
  ⟨32*phase.val+pc.val,by have := phase.isLt; have := pc.isLt; omega⟩

def slot {m : Machine} (n : m.states ≤ 32) (p : Fin 3) (q : Fin m.states) : Label :=
  label p ⟨q.val,q.isLt.trans_le n⟩

def call (m : Machine) (n : m.states ≤ 32) (p : Fin 3) (port : Fin (m.work+2) → Fin 6)
    (ops : (Fin (m.work+2) → StackOp) → Reg StackOp) (pc : Nat) (top : Reg (Option Bool))
    (onExit : Option (Label × Reg StackOp)) :=
  if h : pc < m.states then
    match m.action ⟨pc,h⟩ (fun k => top (port k)) with
    | some (s,op) => some (slot n p s,ops op)
    | none => onExit
  else none

def view {α : Type} (r : Fin 5 → α) (spare : α) : Reg α := ![r 0,r 1,r 2,r 3,r 4,spare]
def scan {α : Type} (r : Fin 5 → α) (saved : α) : Reg α := ![r 2,r 3,r 4,r 0,saved,r 1]
def cut {α : Type} (r : Fin 6 → α) : Reg α := ![r 1,r 3,r 4,r 5,r 0,r 2]

def viewPort (k : Fin 5) : Fin 6 := ⟨k.val,k.isLt.trans (by decide)⟩
def scanPort : Fin 5 → Fin 6 := ![3,5,0,1,2]
def cutPort : Fin 6 → Fin 6 := ![4,0,5,1,2,3]
private def keeps : Reg StackOp := fun _ => .keep

def machine : Machine where
  work := 4
  states := 98
  start := 0
  action q top :=
    let pc := q.val%32
    if q.val/32 = 0 then call HostView.machine (by decide) 0 viewPort (fun r => view r .keep) pc top
      (if pc = 12 then some (label 1 0,keeps) else none)
    else if q.val/32 = 1 then call Scan.machine (by decide) 1 scanPort (fun r => scan r .keep) pc top
      (some (96,keeps))
    else if q.val < 96 then call StableCut.machine (by decide) 2 cutPort cut pc top none
    else if q.val = 96 then
      if (top 0).isNone && (top 1).isNone && (top 2).isNone && (top 3).isNone then
        some (label 2 0,keeps)
      else some (96,![.pop,.pop,.pop,.pop,.keep,.keep])
    else none

def cfg (q : Label) (r : Reg Word) : Frame machine := ⟨q,r⟩

private theorem lift {m : Machine} (n : m.states ≤ 32) (p : Fin 3)
    (port : Fin (m.work+2) → Fin 6)
    (opmap : (Fin (m.work+2) → StackOp) → Reg StackOp) (extend : (Fin (m.work+2) → Word) → Reg Word)
    (reads : ∀ r i, extend r (port i) = r i)
    (writes : ∀ (r : Fin (m.work+2) → Word) (op : Fin (m.work+2) → StackOp),
      (fun k => (opmap op k).apply (extend r k)) = extend fun j => (op j).apply (r j))
    (dispatch : ∀ (q : Fin m.states) (top : Reg (Option Bool)), ∃ exitAct,
      machine.action (slot n p q) top = call m n p port opmap q.val top exitAct)
    {f g : Frame m} {t : Nat} (h : StackSteps m f t g) :
    StackSteps machine (cfg (slot n p f.state) (extend f.stack)) t (cfg (slot n p g.state) (extend g.stack)) := by
  induction h with
  | nil => exact .nil _
  | @cons f q op g t h _ ih =>
    let top : Reg (Option Bool) := fun k => (extend f.stack k).head?
    obtain ⟨onExit,he⟩ := dispatch f.state top
    have hh : m.action f.state (fun k => top (port k)) = some (q,op) := by simpa only [top,reads] using h
    have act : machine.action (slot n p f.state) top = some (slot n p q,opmap op) := by
      rw [he]
      simp only [call,dif_pos f.state.isLt,hh]
    apply StackSteps.cons act
    change StackSteps machine (cfg (slot n p q) (fun j => (opmap op j).apply (extend f.stack j))) _ _
    rw [writes]
    exact ih

theorem liftView  {f g : Frame HostView.machine} {t : Nat} (h : StackSteps HostView.machine f t g) :
    StackSteps machine (cfg (slot (by decide) 0 f.state) (view f.stack [])) t
      (cfg (slot (by decide) 0 g.state) (view g.stack [])) := by
  apply lift (by decide) 0 viewPort (fun r => view r .keep) (fun r => view r []) _ _ _ h
  · intro r i
    fin_cases i <;> rfl
  · intro r op
    funext i
    fin_cases i <;> rfl
  · intro q top
    have hq : q.val < 15 := q.isLt
    have h32 : q.val < 32 := by omega
    simp [machine,slot,label,h32,Nat.mod_eq_of_lt h32]

theorem liftScan (saved : Word) {f g : Frame Scan.machine} {t : Nat} (h : StackSteps Scan.machine f t g) :
    StackSteps machine (cfg (slot (by decide) 1 f.state) (scan f.stack saved)) t
      (cfg (slot (by decide) 1 g.state) (scan g.stack saved)) := by
  apply lift (by decide) 1 scanPort (fun r => scan r .keep) (fun r => scan r saved) _ _ _ h
  · intro r i
    fin_cases i <;> rfl
  · intro r op
    funext i
    fin_cases i <;> rfl
  · intro q top
    have hq : q.val < 18 := q.isLt
    have h32 : q.val < 32 := by omega
    have d : (32*1+q.val)/32 = 1 := by omega
    have r : (32*1+q.val)%32 = q.val := by omega
    have ub : 32*1+q.val < 96 := by omega
    simp [machine,slot,label,d,r]

theorem liftCut  {f g : Frame StableCut.machine} {t : Nat} (h : StackSteps StableCut.machine f t g) :
    StackSteps machine (cfg (slot (by decide) 2 f.state) (cut f.stack)) t
      (cfg (slot (by decide) 2 g.state) (cut g.stack)) := by
  apply lift (by decide) 2 cutPort cut (fun r => cut r) _ _ _ h
  · intro r i
    fin_cases i <;> rfl
  · intro r op
    funext i
    fin_cases i <;> rfl
  · intro q top
    have hq : q.val < 14 := q.isLt
    have h32 : q.val < 32 := by omega
    have d : (32*2+q.val)/32 = 2 := by omega
    have r : (32*2+q.val)%32 = q.val := by omega
    have ub : 32*2+q.val < 96 := by omega
    simp [machine,slot,label,d,r,ub]

/-- Each nonhalting step increases any particular register's height
by at most one. This bounds the garbage cost after the real search. -/
theorem prefixOfRun {m : Machine} {f : Frame m} {t : Nat} {out : Word} (h : m.Runs f t out) :
    ∃ s g, t = s+1 ∧ StackSteps m f s g ∧ m.action g.state (fun k => (g.stack k).head?) = none ∧
      g.stack ⟨1,by omega⟩ = out ∧ ∀ j, (g.stack j).length ≤ (f.stack j).length+s := by
  induction h with
  | halt h => exact ⟨0,_,rfl,.nil _,h,rfl,fun _ => by omega⟩
  | @next f q op t output h _ ih =>
    obtain ⟨s,g,rfl,run,halt,hout,bound⟩ := ih
    refine ⟨s+1,g,rfl,.cons h run,halt,hout,fun j => ?_⟩
    have hj := bound j
    have grow : ((op j).apply (f.stack j)).length ≤ (f.stack j).length+1 := by
      cases op j <;> cases f.stack j <;> simp [StackOp.apply]
      omega
    change (g.stack j).length ≤ ((op j).apply (f.stack j)).length+s at hj
    omega

#print axioms liftView
#print axioms liftScan
#print axioms liftCut
#print axioms prefixOfRun
end WidthPaper.ReadTwo.Complete.HostMachine
