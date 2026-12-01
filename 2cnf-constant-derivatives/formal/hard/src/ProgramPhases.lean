import StackTape

namespace WidthPaper

def Program.phases : Program → List Machine
  | .primitive M => [M]
  | .then a b => phases a ++ phases b

theorem Program.phases_nonempty (p : Program) : p.phases ≠ [] := by
  induction p with
  | primitive M => simp [phases]
  | «then» a b ha hb => simp [phases,ha]

/-- Each list cell uses its own initial work tapes. Count one phase transfer
after each cell, including a sentinel after the final cell. -/
inductive PhaseRuns : List Machine → Word → Nat → Word → Prop
  | nil (input : Word) : PhaseRuns [] input 0 input
  | cons {M ms input mid out t u}
      (head : M.Runs (M.initial input) t mid) (tail : PhaseRuns ms mid u out) :
      PhaseRuns (M :: ms) input (t+1+u) out

theorem PhaseRuns.positive {ms : List Machine} {input output : Word} {t : Nat}
    (h : PhaseRuns ms input t output) (hne : ms ≠ []) : 0 < t := by
  cases h with
  | nil _ => exact (hne rfl).elim
  | cons head tail => omega

theorem PhaseRuns.append_iff (ms ns : List Machine) (input output : Word) (t : Nat) :
    PhaseRuns (ms ++ ns) input t output ↔
      ∃ mid a b, t = a+b ∧ PhaseRuns ms input a mid ∧ PhaseRuns ns mid b output := by
  induction ms generalizing input output t with
  | nil =>
    constructor
    · intro h
      exact ⟨input,0,t,by simp,.nil _,h⟩
    · rintro ⟨mid,a,b,rfl,ha,hb⟩
      cases ha
      simpa using hb
  | cons M ms ih =>
    constructor
    · intro h
      cases h with
      | cons head tail =>
        obtain ⟨mid,a,b,rfl,ha,hb⟩ := (ih _ _ _).mp tail
        exact ⟨mid,_,b,by omega,.cons head ha,hb⟩
    · rintro ⟨mid,a,b,rfl,ha,hb⟩
      cases ha with
      | cons head tail =>
        have htail := (ih _ _ _).mpr ⟨mid,_,b,rfl,tail,hb⟩
        have h := PhaseRuns.cons head htail
        simpa only [Nat.add_assoc] using h

private theorem PhaseRuns.single {M : Machine} {input output : Word} {t : Nat}
    (h : PhaseRuns [M] input t output) :
    ∃ u, t = u+1 ∧ M.Runs (M.initial input) u output := by
  cases h with
  | cons head tail =>
    cases tail
    exact ⟨_,by omega,head⟩

theorem Program.runs_iff_phases (p : Program) (input output : Word) (t : Nat) :
    p.Runs input t output ↔ PhaseRuns p.phases input (t+1) output := by
  induction p generalizing input output t with
  | primitive M =>
    constructor
    · rintro ⟨h⟩
      simpa [phases] using PhaseRuns.cons h (PhaseRuns.nil output)
    · intro h
      obtain ⟨u,hu,head⟩ := PhaseRuns.single h
      exact .primitive ((show u = t by omega) ▸ head)
  | «then» p q ihp ihq =>
    rw [phases,PhaseRuns.append_iff]
    constructor
    · intro h
      cases h with
      | @«then» _ _ _ mid _ a b hleft hright =>
        exact ⟨mid,a+1,b+1,by omega,(ihp _ _ _).mp hleft,(ihq _ _ _).mp hright⟩
    · rintro ⟨mid,a,b,hcost,ha,hb⟩
      have hpa := ha.positive p.phases_nonempty
      have hpb := hb.positive q.phases_nonempty
      have ha' : PhaseRuns p.phases input ((a-1)+1) mid := by
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)]
      have hb' : PhaseRuns q.phases mid ((b-1)+1) output := by
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      have hr := Program.Runs.then ((ihp _ _ _).mpr ha') ((ihq _ _ _).mpr hb')
      rwa [show a-1+1+(b-1) = t by omega] at hr

end WidthPaper
