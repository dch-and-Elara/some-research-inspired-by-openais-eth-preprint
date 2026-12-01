import ReadTwoStackBody

namespace WidthPaper.ReadTwo.StackRaw

private def headerState (q : Fin 8) : Fin 25 := ⟨q.val, by have := q.isLt; omega⟩
private def bodyState (q : Fin 17) : Fin 25 := ⟨8+q.val, by have := q.isLt; omega⟩

private def headerExtend {α : Type} (f : Fin 6 → α) (extra : α) : Fin 7 → α :=
  fun i => if h : i.val < 6 then f ⟨i.val,h⟩ else extra

private def bodyExtend {α : Type} (f : Fin 4 → α) (header : Fin 3 → α) : Fin 7 → α :=
  ![f 0,f 1,f 2,header 0,header 1,header 2,f 3]

private def bodySlot (i : Fin 4) : Fin 7 := ![0,1,2,6] i

private def headerPeek (top : Fin 7 → Option Bool) (i : Fin 6) : Option Bool :=
  top ⟨i.val, i.isLt.trans (by decide)⟩

private def bodyPeek (top : Fin 7 → Option Bool) (i : Fin 4) : Option Bool :=
  top (bodySlot i)

/-- A single physical control program consumes both the original header and
the original clause stream. The body reuses input, output and length stacks.
Header fields remain saved in separate stacks for subsequent validation. -/
def machine : Machine where
  work := 5
  states := 25
  start := 0
  action q top :=
    if hq : q.val < 8 then
      if q.val = 6 then some (bodyState 0,fun _ => .keep)
      else
        (StackHeader.machine.action ⟨q.val,hq⟩
          (headerPeek top)).map
          (fun (s,op) => (headerState s,headerExtend op .keep))
    else
      (StackBody.machine.action ⟨q.val-8,by change q.val-8 < 17; have := q.isLt; omega⟩
        (bodyPeek top)).map
        (fun (s,op) => (bodyState s,bodyExtend op (fun _ => .keep)))

private def headerFrame (f : Frame StackHeader.machine) : Frame machine :=
  ⟨headerState f.state,headerExtend f.stack []⟩

private def bodyFrame (f : Frame StackBody.machine) (header : Fin 3 → Word) : Frame machine :=
  ⟨bodyState f.state,bodyExtend f.stack header⟩

private theorem header_transition {f : Frame StackHeader.machine}
    {q : Fin StackHeader.machine.states} {op : Fin (StackHeader.machine.work+2) → StackOp}
    (h : StackHeader.machine.action f.state (fun i => (f.stack i).head?) = some (q,op)) :
    machine.action (headerFrame f).state (fun i => ((headerFrame f).stack i).head?) =
      some (headerState q, headerExtend op .keep) := by
  have hne : f.state.val ≠ 6 := by
    intro he
    have hs : f.state = (6 : Fin 8) := Fin.ext he
    rw [hs] at h
    have hn : StackHeader.machine.action (6 : Fin 8) (fun i => (f.stack i).head?) = none := rfl
    exact Option.noConfusion (hn.symm.trans h)
  have hview : headerPeek (fun i => (headerExtend f.stack [] i).head?) =
      (fun i : Fin 6 => (f.stack i).head?) := by
    funext i
    simp [headerPeek,headerExtend,i.isLt]
  have hd : f.state.val < 8 := f.state.isLt
  simp only [machine,headerFrame,headerState,dif_pos hd,if_neg hne]
  change (StackHeader.machine.action f.state (headerPeek _)).map _ = _
  rw [hview]
  exact congrArg (Option.map (fun p => (headerState p.1,headerExtend p.2 .keep))) h

private theorem header_lift {f g : Frame StackHeader.machine} {time : Nat}
    (h : StackSteps StackHeader.machine f time g) :
    StackSteps machine (headerFrame f) time (headerFrame g) := by
  induction h with
  | nil => exact StackSteps.nil _
  | @cons f q op g t h _ ih =>
    apply StackSteps.cons (header_transition h)
    have hs : (fun j => (headerExtend op .keep j).apply (headerExtend f.stack [] j)) =
        headerExtend (fun j => (op j).apply (f.stack j)) [] := by
      funext i
      by_cases hi : i.val < 6 <;> simp [headerExtend,hi,StackOp.apply]
    change StackSteps machine
      ⟨headerState q,fun j => (headerExtend op .keep j).apply (headerExtend f.stack [] j)⟩ t _
    exact (congrArg (fun st : Fin 7 → Word => (⟨headerState q,st⟩ : Frame machine)) hs).symm ▸ ih

private theorem body_transition (f : Frame StackBody.machine) (header : Fin 3 → Word) :
    machine.action (bodyFrame f header).state (fun i => ((bodyFrame f header).stack i).head?) =
      (StackBody.machine.action f.state (fun i => (f.stack i).head?)).map
        (fun (s,op) => (bodyState s,bodyExtend op (fun _ => .keep))) := by
  have hview : bodyPeek (fun i => (bodyExtend f.stack header i).head?) =
      (fun i => (f.stack i).head?) := by
    funext i
    fin_cases i <;> rfl
  have hn : ¬8 + f.state.val < 8 := by omega
  have hi : (⟨8+f.state.val-8,by have hf : f.state.val < 17 := f.state.isLt; omega⟩ : Fin 17) = f.state := by
    apply Fin.ext
    simp
  simp only [machine,bodyFrame,bodyState,dif_neg hn,hi]
  rw [hview]

private theorem body_lift {f : Frame StackBody.machine} {time : Nat} {out : Word}
    (h : StackBody.machine.Runs f time out) (header : Fin 3 → Word) :
    machine.Runs (bodyFrame f header) time out := by
  induction h with
  | @halt f h =>
    have hh := body_transition f header
    rw [h] at hh
    exact Machine.Runs.halt hh
  | @next f q op t out h _ ih =>
    have hh := body_transition f header
    rw [h] at hh
    apply Machine.Runs.next hh
    have hs : (fun j => (bodyExtend op (fun _ => .keep) j).apply (bodyExtend f.stack header j)) =
        bodyExtend (fun j => (op j).apply (f.stack j)) header := by
      funext j
      fin_cases j <;> rfl
    change machine.Runs ⟨bodyState q,
      fun j => (bodyExtend op (fun _ => .keep) j).apply (bodyExtend f.stack header j)⟩ t out
    exact (congrArg (fun st : Fin 7 → Word => (⟨bodyState q,st⟩ : Frame machine)) hs).symm ▸ ih

private theorem header_body_transition (i : Word) (fields : Fin 3 → Word) :
    StackSteps machine (headerFrame (StackHeader.frame 6 i [] [] fields)) 1
      (bodyFrame (StackBody.machine.initial i) fields) := by
  have ha : machine.action (headerFrame (StackHeader.frame 6 i [] [] fields)).state
      (fun j => ((headerFrame (StackHeader.frame 6 i [] [] fields)).stack j).head?) =
      some (bodyState 0,fun _ => StackOp.keep) := rfl
  apply StackSteps.cons ha
  have hs : (headerFrame (StackHeader.frame 6 i [] [] fields)).stack =
      (bodyFrame (StackBody.machine.initial i) fields).stack := by
    funext j
    fin_cases j <;> rfl
  change StackSteps machine ⟨bodyState 0,(headerFrame (StackHeader.frame 6 i [] [] fields)).stack⟩ 0 _
  rw [hs]
  exact StackSteps.nil _

def program : Program := .primitive machine

def headerFields (x : Raw2CNF) : Fin 3 → Word :=
  StackHeader.fields (StackHeader.payload x.n).reverse (StackHeader.payload x.budget).reverse
    (StackHeader.payload x.clauses.length).reverse

/-- Entry frame for the body processor, with header fields available at
stacks 3, 4 and 5. Stack zero still holds the original clause stream. -/
def bodyEntry (x : Raw2CNF) : Frame machine :=
  bodyFrame (StackBody.machine.initial (StackBody.original x)) (headerFields x)

def headerSteps (x : Raw2CNF) : Nat :=
  ((2*(StackHeader.payload x.n).length+2)+(2*(StackHeader.payload x.budget).length+2)+
    (2*(StackHeader.payload x.clauses.length).length+2))+1

theorem raw_to_body (x : Raw2CNF) :
    StackSteps machine (machine.initial x.word) (headerSteps x) (bodyEntry x) := by
  have hi : machine.initial x.word = headerFrame (StackHeader.machine.initial x.word) := by
    apply congrArg (fun st : Fin 7 → Word => (⟨(0 : Fin 25),st⟩ : Frame machine))
    funext j
    fin_cases j <;> rfl
  rw [hi]
  exact (header_lift (StackHeader.raw_header_steps x)).trans
    (header_body_transition (StackBody.original x) (headerFields x))

/-- Linear physical decoding of a canonical raw word. The result is the
clause stream with each identifier in the scanner's key-field encoding. -/
theorem program_runs (x : Raw2CNF) :
    ∃ t ≤ 3*x.word.length+8,
      program.Runs x.word t (true::StackBody.encoded x) := by
  let n := StackHeader.payload x.n
  let k := StackHeader.payload x.budget
  let m := StackHeader.payload x.clauses.length
  let i := StackBody.original x
  obtain ⟨t,ht,hr⟩ := StackBody.program_runs x
  obtain ⟨hr⟩ := hr
  have hbody : machine.Runs (bodyEntry x) t (true::StackBody.encoded x) :=
    body_lift hr (headerFields x)
  have headLen (j : Nat) : (natWord j).length = 2*(StackHeader.payload j).length+1 := by
    simp only [natWord,StackHeader.payload,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil]
    omega
  have hw : x.word.length = 2*n.length+1+(2*k.length+1)+(2*m.length+1)+i.length := by
    simp only [Raw2CNF.word,listWord,List.length_append,headLen,n,k,m,i,StackBody.original]
    omega
  refine ⟨headerSteps x+t, ?_, .primitive ((raw_to_body x).run hbody)⟩
  change t ≤ 3*i.length+3 at ht
  change ((2*n.length+2)+(2*k.length+2)+(2*m.length+2))+1+t ≤ _
  omega

#print axioms raw_to_body
#print axioms program_runs

end WidthPaper.ReadTwo.StackRaw

