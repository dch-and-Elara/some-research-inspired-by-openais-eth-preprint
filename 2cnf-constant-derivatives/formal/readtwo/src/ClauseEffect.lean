import ClauseProgram
namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def bytes (es : List Event) : Word := eventWord (es.map eventNumber)
def picked (r : Bank Word) :=
  if freshLit leftSign leftAnchor leftTip (tops r) then r leftId
  else if freshLit rightSign rightAnchor rightTip (tops r) then r rightId else []
def newSide (r : Bank Word) : Bool := freshSlot (tops r) == 2
def oldSide (r : Bank Word) : Bool := one side (tops r)
def newEvent (r : Bank Word) := Event.introduce (sideSlot (newSide r))
def oldEvent (r : Bank Word) := Event.forget (sideSlot (oldSide r))
def storedEvents (r : Bank Word) : List Event :=
  (if (picked r).isEmpty then [] else [newEvent r]) ++ [.clause (frameTable r)] ++
    (if (r tip).isEmpty then [] else [oldEvent r])

private theorem small_bytes_intro (b : Bool) :
    (codeWord (eventNumber (.introduce (sideSlot b)))).reverse =
      false::List.replicate (if b then 2 else 1) true := by cases b <;> rfl
private theorem small_bytes_forget (b : Bool) :
    (codeWord (eventNumber (.forget (sideSlot b)))).reverse =
      false::List.replicate (if b then 5 else 4) true := by cases b <;> rfl

private theorem select_eq (r : Bank Word) (fr : r fresh = []) :
    selectFresh.eval r = StackBlocks.set r fresh (picked r) := by
  simp only [selectFresh,LinearBlock.cond,LinearBlock.copyReg,LinearBlock.nop,picked,fr,List.append_nil]
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  rw [← fr]
  exact (Function.update_eq_self ..).symm

private theorem emit_eq (r : Bank Word) :
    emitFresh.eval r = StackBlocks.set r events
      ((if (r fresh).isEmpty then [] else (codeWord (eventNumber (newEvent r))).reverse)++r events) := by
  simp only [emitFresh,LinearBlock.cond,LinearBlock.writeEvent,LinearBlock.nop,newEvent,small_bytes_intro,newSide]
  cases ef : r fresh <;> simp [occupied,tops,ef,StackBlocks.set,Function.update_eq_self]
  split <;> rfl

private theorem retire_eq (r : Bank Word) :
    retireTip.eval r = StackBlocks.set r events
      ((if (r tip).isEmpty then [] else (codeWord (eventNumber (oldEvent r))).reverse)++r events) := by
  simp only [retireTip,LinearBlock.cond,LinearBlock.writeEvent,LinearBlock.nop,oldEvent,small_bytes_forget,oldSide]
  cases ef : r tip <;> simp [occupied,tops,ef,StackBlocks.set,Function.update_eq_self]
  split <;> rfl

private theorem side_eq (r : Bank Word) : updateSide.eval r =
    StackBlocks.set r side (if (r fresh).isEmpty then [] else [newSide r]) := by
  cases ef : r fresh with
  | nil => simp [updateSide,LinearBlock.cond,LinearBlock.wipe,occupied,tops,ef]
  | cons b bs =>
    simp only [updateSide,LinearBlock.cond,occupied,tops,ef,List.head?_cons,Option.isSome_some,if_true,
      LinearBlock.seq,LinearBlock.action,LinearBlock.wipe,List.isEmpty_cons,Bool.false_eq_true,if_false]
    funext j
    fin_cases j <;> rfl

def postBank (r : Bank Word) (key sg ev : Word) : Bank Word :=
  ![r 0,r 1,r 2,r 3,r 4,r 5,r 6,r 7,r 8,r 9,r 10,r anchor,key,sg,[],[],[],[],[],[],[],[],
    r saved,r selected,r query,r tmp,r tmpB,r tokens,r scratch,r other,ev,r ok,[],r unusedVar]

/-- Exact effects of the actual post-classification scheduler code.
The clause code is derived from its two classified signed lanes. -/
theorem tail_effect (r : Bank Word) (emptyFresh : r fresh = []) :
    clauseTail.eval r = postBank r (picked r)
      (if (picked r).isEmpty then [] else [newSide r])
      ((bytes (storedEvents r)).reverse++r events) := by
  let f := picked r
  let s := StackBlocks.set r fresh f
  let e₁ := (if f.isEmpty then [] else (codeWord (eventNumber (newEvent r))).reverse)++r events
  let a := StackBlocks.set s events e₁
  let e₂ := (codeWord (eventNumber (.clause (frameTable r)))).reverse++e₁
  let b := StackBlocks.set a events e₂
  let e₃ := (if (r tip).isEmpty then [] else (codeWord (eventNumber (oldEvent r))).reverse)++e₂
  let d := StackBlocks.set b events e₃
  let side' : Word := if f.isEmpty then [] else [newSide r]
  have hs : selectFresh.eval r = s := select_eq _ emptyFresh
  have ha : emitFresh.eval s = a := by rw [emit_eq]; rfl
  have hb : LinearBlock.writeTable.eval a = b := rfl
  have hd : retireTip.eval b = d := by rw [retire_eq]; rfl
  have he : updateSide.eval d = StackBlocks.set d side side' := by rw [side_eq]; rfl
  have joined : e₃ = (bytes (storedEvents r)).reverse++r events := by
    dsimp only [e₃,e₂,e₁,f,storedEvents]
    cases hf : (picked r).isEmpty <;> cases ht : (r tip).isEmpty <;>
      simp [bytes,eventWord,List.reverse_append,List.append_assoc]
  simp only [clauseTail,LinearBlock.seq]
  rw [hs,ha,hb,hd,he,← joined]
  change _ = postBank r f side' e₃
  funext j
  fin_cases j <;> first | rfl | exact List.append_nil _

#print axioms tail_effect
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
