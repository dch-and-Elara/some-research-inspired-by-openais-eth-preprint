import HostMachine

namespace WidthPaper.ReadTwo.Complete.HostMachine

open BodyMachine (signedStream signedClause)
set_option autoImplicit false
set_option maxHeartbeats 3500000

private theorem call_halt (m : Machine) (n : m.states ≤ 32) (p : Fin 3)
    (port : Fin (m.work+2) → Fin 6) (ops : (Fin (m.work+2) → StackOp) → Reg StackOp)
    (q : Fin m.states) (top : Reg (Option Bool)) (exitAct)
    (stop : m.action q (fun k => top (port k)) = none) :
    call m n p port ops q.val top exitAct = exitAct := by
  obtain ⟨q,hq⟩ := q
  simp only [call,dif_pos hq,stop]

private theorem advance {q s : Label} {r r' : Reg Word} {op : Reg StackOp}
    (h : machine.action q (fun k => (r k).head?) = some (s,op))
    (he : (fun k => (op k).apply (r k)) = r') : StackSteps machine (cfg q r) 1 (cfg s r') := by
  apply StackSteps.cons h
  change StackSteps machine (cfg s (fun k => (op k).apply (r k))) 0 _
  rw [he]
  exact .nil _

def working (x y z u saved pos : Word) : Reg Word := ![x,y,z,u,saved,pos]

private theorem clear (x y z u saved pos : Word) :
    ∃ t ≤ x.length+y.length+z.length+u.length+1,
      StackSteps machine (cfg 96 (working x y z u saved pos)) t
        (cfg (label 2 0) (working [] [] [] [] saved pos)) := by
  by_cases allEmpty : x = [] ∧ y = [] ∧ z = [] ∧ u = []
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := allEmpty
    exact ⟨1,by simp,advance (op := fun _ => .keep) rfl rfl⟩
  · let op : Reg StackOp := ![.pop,.pop,.pop,.pop,.keep,.keep]
    have h : StackSteps machine (cfg 96 (working x y z u saved pos)) 1
        (cfg 96 (working x.tail y.tail z.tail u.tail saved pos)) := by
      apply advance (op := op)
      · change (if (x.head?).isNone && (y.head?).isNone && (z.head?).isNone && (u.head?).isNone then _ else _) = _
        have no : ¬((x.head?).isNone && (y.head?).isNone && (z.head?).isNone && (u.head?).isNone) = true := by
          simpa [and_assoc] using allEmpty
        simp only [if_neg no]
        rfl
      · funext i
        fin_cases i <;> rfl
    have dec : x.tail.length+y.tail.length+z.tail.length+u.tail.length < x.length+y.length+z.length+u.length := by
      simp only [List.length_tail]
      have sizes : ¬(x.length=0 ∧ y.length=0 ∧ z.length=0 ∧ u.length=0) := by simpa using allEmpty
      omega
    obtain ⟨t,ht,run⟩ := clear x.tail y.tail z.tail u.tail saved pos
    exact ⟨1+t,by omega,h.trans run⟩
termination_by x.length+y.length+z.length+u.length

private theorem foundSplit {α : Type} (p : α → Bool) (xs : List α) {i : Nat}
    (hi : xs.findIdx? p = some i) : ∃ pre x post, xs = pre++x::post ∧ i = pre.length ∧
      pluck p xs = some (x,pre++post) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : p x = true
    · simp [List.findIdx?_cons,h] at hi
      exact ⟨[],x,xs,rfl,hi.symm,by simp [pluck,h]⟩
    · cases e : xs.findIdx? p with
      | none => simp [List.findIdx?_cons,h,e] at hi
      | some j =>
        obtain ⟨pre,y,post,eq,rfl,hp⟩ := ih e
        simp [List.findIdx?_cons,h,e] at hi
        refine ⟨x::pre,y,post,by rw [eq]; rfl,by simp; omega,?_⟩
        simp [pluck,h,hp]

def start (key : Word) (cs : List NumClause) : Frame machine :=
  cfg (label 0 0) (view (HostView.frame 0 (signedStream cs) (StackLookup.field key).reverse [] [] []).stack [])

/-- One physical operation derives the search projection from signed
records, looks up the first occurrence, and stably removes precisely that
record, returning all literal signs on the selected clause. -/
theorem findRemove (key : Word) (cs : List NumClause) (arity : ∀ c ∈ cs, c.length ≤ 2) :
    ∃ t ≤ 100*((signedStream cs).length+(Scan.setup key (cs.map slots)).length+
        key.length+cs.length+1), ∃ g, StackSteps machine (start key cs) t g ∧
      match pluck (containsId key) cs with
      | none => g = cfg (label 2 13) (cut (StableCut.frame 13 (signedStream cs) [] [] [] []).stack)
      | some (cl,rest) => g = cfg (label 2 12) (cut (StableCut.frame 12 (signedStream rest) [] [] [] (signedClause cl)).stack) := by
  let wire := Scan.setup key (cs.map slots)
  let saved := signedStream cs
  obtain ⟨a,ha,make⟩ := HostView.prepare key cs arity
  have prep := liftView make
  have enter : StackSteps machine
      (cfg (label 0 12) (view (HostView.frame 12 [] [] [] wire saved).stack [])) 1
      (cfg (label 1 0) (scan (Scan.machine.initial wire).stack saved)) := by
    apply advance (op := fun _ => .keep) rfl
    funext i
    fin_cases i <;> rfl
  obtain ⟨s,hs,lookup⟩ := physical_find_pending key cs arity
  cases lookup with
  | primitive lookup =>
    obtain ⟨v,f,ht,path,stop,hout,heights⟩ := prefixOfRun lookup
    have real := liftScan saved path
    have switch : StackSteps machine (cfg (slot (by decide) 1 f.state) (scan f.stack saved)) 1
        (cfg 96 (scan f.stack saved)) := by
      apply advance (op := fun _ => .keep)
      · have lt : f.state.val < 18 := f.state.isLt
        have d : (32+f.state.val)/32 = 1 := by omega
        have r : (32+f.state.val)%32 = f.state.val := by omega
        let top : Reg (Option Bool) := fun k => (scan f.stack saved k).head?
        have dispatch : ∃ exitAct, machine.action (slot (m := Scan.machine) (by decide) 1 f.state) top =
            call Scan.machine (by decide) 1 scanPort (fun op => scan op .keep) f.state.val top exitAct ∧
            exitAct = some ((96 : Label),fun _ => StackOp.keep) := by
          refine ⟨_,?_,rfl⟩
          simp [machine,slot,label,d,r]
          rfl
        obtain ⟨_,he,rfl⟩ := dispatch
        change machine.action _ top = _
        rw [he]
        have reads : (fun k => top (scanPort k)) = (fun k => (f.stack k).head?) := by
          funext k
          fin_cases k <;> rfl
        have st := (congrArg (Scan.machine.action f.state) reads).trans stop
        exact call_halt _ _ _ _ _ _ _ _ st
      · rfl
    have head := ((prep.trans enter).trans real).trans switch
    obtain ⟨c,hc,reset⟩ := clear (f.stack 2) (f.stack 3) (f.stack 4) (f.stack 0) saved (f.stack 1)
    have h := head.trans reset
    have sizes (i : Fin 5) : (f.stack i).length ≤ wire.length+v := by
      have hh := heights i
      have h0 : ((Scan.machine.initial wire).stack i).length ≤ wire.length := by
        fin_cases i <;> simp [Machine.initial]
      exact hh.trans (Nat.add_le_add_right h0 _)
    have h0 := sizes 0
    have h2 := sizes 2
    have h3 := sizes 3
    have h4 := sizes 4
    have rwSize : (Scan.rowStream (cs.map slots)).length ≤ wire.length := by
      simp [wire,Scan.setup]
    change (f.stack (1 : Fin 5)) = _ at hout
    rw [hout] at h
    cases idx : cs.findIdx? (containsId key) with
    | none =>
      have missing : pluck (containsId key) cs = none := by rw [pluck_split,cutAt,idx]; rfl
      rw [missing]
      simp only [idx] at h
      have exitStep : StackSteps machine (cfg (label 2 0) (working [] [] [] [] saved [])) 1
          (cfg (label 2 13) (cut (StableCut.frame 13 saved [] [] [] []).stack)) := by
        apply advance (op := cut (fun _ => .keep)) rfl
        funext j
        fin_cases j <;> rfl
      refine ⟨a+1+v+1+c+1,?_,_,h.trans exitStep,rfl⟩
      change a ≤ 2*saved.length+wire.length+cs.length+3 at ha
      change _ ≤ 100*(saved.length+wire.length+key.length+cs.length+1)
      omega
    | some i =>
      obtain ⟨pre,cl,post,eq,hi,hpluck⟩ := foundSplit (containsId key) cs idx
      rw [hpluck]
      simp only [idx,hi] at h
      obtain ⟨u,hu,extract⟩ := StableCut.remove_position pre cl post
      have extracted := liftCut extract
      have mid : cfg (label 2 0) (working [] [] [] [] saved (List.replicate pre.length true++[false])) =
          cfg (slot (m := StableCut.machine) (by decide) 2 (0 : Fin 14))
            (cut (StableCut.frame 0 (signedStream (pre++cl::post)) (List.replicate pre.length true++[false]) [] [] []).stack) := by
        simp only [saved,eq]
        rfl
      rw [mid] at h
      refine ⟨a+1+v+1+c+u,?_,_,h.trans extracted,rfl⟩
      change a ≤ 2*saved.length+wire.length+cs.length+3 at ha
      have hlen : pre.length ≤ cs.length := by rw [eq]; simp
      change _ ≤ 100*(saved.length+wire.length+key.length+cs.length+1)
      have same : signedStream (pre++cl::post) = saved := congrArg signedStream eq.symm
      rw [same] at hu
      omega

#print axioms findRemove
end WidthPaper.ReadTwo.Complete.HostMachine
