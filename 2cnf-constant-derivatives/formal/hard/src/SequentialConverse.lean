import PhysicalPhases

namespace WidthPaper.Emitter.StackSequential

private def leftState (L R : Machine) (q : Fin L.states) :
    Fin (L.states + R.states) := ⟨q.val,by have := q.isLt; omega⟩

private def rightState (L R : Machine) (q : Fin R.states) :
    Fin (L.states + R.states) := ⟨L.states+q.val,by have := q.isLt; omega⟩

private def physicalOp {a b : Nat} (back : Fin b → Option (Fin a))
    (ops : Fin a → StackOp) (j : Fin b) : StackOp :=
  ((back j).map ops).getD .keep

private def projectRight (L R : Machine) (q : Fin R.states)
    (ss : Physical L R → Word) : Frame R := ⟨q,ss ∘ rightRef L R⟩

private def projectLeft (L R : Machine) (q : Fin L.states)
    (ss : Physical L R → Word) : Frame L := ⟨q,ss ∘ leftRef L R⟩

private theorem left_transition (L R : Machine) (q : Fin L.states)
    (ss : Physical L R → Word) :
    (joined L R).action (leftState L R q) (fun j => (ss j).head?) =
      match L.action q (fun j => (ss (leftRef L R j)).head?) with
      | none => some (rightState L R R.start,fun _ => .keep)
      | some (next,ops) => some (leftState L R next,physicalOp (leftBack L R) ops) := by
  simp [joined,leftState,q.isLt,Function.comp_def]
  cases L.action q (fun j => (ss (leftRef L R j)).head?) with
  | none => rfl
  | some a => cases a; rfl

private theorem right_transition (L R : Machine) (q : Fin R.states)
    (ss : Physical L R → Word) :
    (joined L R).action (rightState L R q) (fun j => (ss j).head?) =
      (R.action q (fun j => (ss (rightRef L R j)).head?)).map
        (fun (next,ops) => (rightState L R next,physicalOp (rightBack L R) ops)) := by
  have hn : ¬ L.states+q.val < L.states := by omega
  simp [joined,rightState,hn,Function.comp_def]
  rfl

private theorem unjoinRight {L R : Machine} {q : Fin R.states}
    {ss : Physical L R → Word} {t : Nat} {out : Word}
    (h : (joined L R).Runs ⟨rightState L R q,ss⟩ t out) :
    R.Runs (projectRight L R q ss) t out := by
  induction t generalizing q ss out with
  | zero => cases h
  | succ t ih =>
    cases h with
    | halt hstop =>
      have hs : R.action q (fun j => (ss (rightRef L R j)).head?) = none := by
        change (joined L R).action (rightState L R q) (fun j => (ss j).head?) = none at hstop
        rw [right_transition] at hstop
        exact Option.map_eq_none_iff.mp hstop
      exact .halt hs
    | next hstep ht =>
      rename_i next ops
      change (joined L R).action (rightState L R q) (fun j => (ss j).head?) =
        some (next,ops) at hstep
      rw [right_transition] at hstep
      cases ha : R.action q (fun j => (ss (rightRef L R j)).head?) with
      | none => simp [ha] at hstep
      | some pair =>
        obtain ⟨q',op⟩ := pair
        rw [ha,Option.map_some] at hstep
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        apply Machine.Runs.next ha
        have hu := ih ht
        convert hu using 1
        congr 1
        funext j
        simp [projectRight,physicalOp]

private theorem unjoinLeft {L R : Machine} {q : Fin L.states}
    {ss : Physical L R → Word} {t : Nat} {out : Word}
    (h : (joined L R).Runs ⟨leftState L R q,ss⟩ t out)
    (fresh : ∀ i : Fin (R.work+2), i.val ≠ 0 → ss (rightRef L R i) = []) :
    ∃ a b mid, t = a+b ∧ L.Runs (projectLeft L R q ss) a mid ∧
      R.Runs (R.initial mid) b out := by
  induction t generalizing q ss out with
  | zero => cases h
  | succ t ih =>
    cases h with
    | halt hstop =>
      change (joined L R).action (leftState L R q) (fun j => (ss j).head?) = none at hstop
      rw [left_transition] at hstop
      split at hstop <;> contradiction
    | next hstep ht =>
      rename_i next ops
      change (joined L R).action (leftState L R q) (fun j => (ss j).head?) =
        some (next,ops) at hstep
      rw [left_transition] at hstep
      cases ha : L.action q (fun j => (ss (leftRef L R j)).head?) with
      | none =>
        rw [ha] at hstep
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        let mid := ss (leftRef L R ⟨1,by omega⟩)
        refine ⟨1,t,mid,by omega,.halt ha,?_⟩
        have hr := unjoinRight ht
        have he : projectRight L R R.start (fun j => StackOp.keep.apply (ss j)) =
            R.initial mid := by
          change Frame.mk R.start _ = Frame.mk R.start _
          congr 1
          funext j
          change ss (rightRef L R j) = if j.val=0 then mid else []
          by_cases hj : j.val=0
          · have he : j = ⟨0,by omega⟩ := Fin.ext hj
            rw [if_pos hj,he]
            rfl
          · exact (fresh j hj).trans (if_neg hj).symm
        change R.Runs (projectRight L R R.start (fun j => StackOp.keep.apply (ss j))) t out at hr
        rwa [he] at hr
      | some pair =>
        obtain ⟨q',op⟩ := pair
        rw [ha] at hstep
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
        have hF (i : Fin (R.work+2)) (hi : i.val ≠ 0) :
            (physicalOp (leftBack L R) op (rightRef L R i)).apply (ss (rightRef L R i)) = [] := by
          simp [physicalOp,left_preserves_right L R i hi,StackOp.apply,fresh i hi]
        obtain ⟨a,b,mid,hab,hl,hr⟩ := ih ht hF
        refine ⟨a+1,b,mid,by omega,?_,hr⟩
        apply Machine.Runs.next ha
        convert hl using 1
        congr 1
        funext j
        simp [projectLeft,physicalOp]

theorem decompose {L R : Machine} {input out : Word} {t : Nat}
    (h : (joined L R).Runs ((joined L R).initial input) t out) :
    ∃ a b mid, t = a+b ∧ L.Runs (L.initial input) a mid ∧ R.Runs (R.initial mid) b out := by
  let ss := ((joined L R).initial input).stack
  have hFresh (i : Fin (R.work+2)) (hi : i.val ≠ 0) : ss (rightRef L R i) = [] := by
    change (if (rightRef L R i).val = 0 then input else []) = []
    by_cases h1 : i.val = 1 <;> simp [rightRef,hi,h1]
  obtain ⟨a,b,mid,hab,hl,hr⟩ := unjoinLeft h hFresh
  have he : projectLeft L R L.start ss = L.initial input := by
    change Frame.mk L.start _ = Frame.mk L.start _
    congr 1
    funext i
    change (if (leftRef L R i).val = 0 then input else []) = if i.val=0 then input else []
    by_cases hi : i.val = 0 <;> simp [leftRef,hi]
  exact ⟨a,b,mid,hab,he ▸ hl,hr⟩

end WidthPaper.Emitter.StackSequential

namespace WidthPaper

theorem Program.flatten_reverse {p : Program} {input output : Word} {u : Nat}
    (hflat : p.flatten.Runs (p.flatten.initial input) u output) :
    p.Runs input (u+p.switches) output := by
  induction p generalizing input output u with
  | primitive m => exact .primitive hflat
  | «then» p q ihp ihq =>
    obtain ⟨a,b,mid,hab,hl,hr⟩ := Emitter.StackSequential.decompose hflat
    have h := Program.Runs.then (ihp hl) (ihq hr)
    have he : (a+p.switches)+1+(b+q.switches) = u+(p.then q).switches := by
      simp only [Program.switches]
      omega
    exact he ▸ h

end WidthPaper

#print axioms WidthPaper.Program.flatten_reverse

