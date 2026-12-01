import ProgramPhases
import StackSequential

namespace WidthPaper

def Program.switches : Program → Nat
  | .primitive _ => 0
  | .then p q => p.switches + q.switches + 1

/-- Flatten to a single finite-control machine with actual shared physical
stacks, using the already verified primitive join. -/
def Program.flatten : Program → Machine
  | .primitive m => m
  | .then p q => Emitter.StackSequential.joined p.flatten q.flatten

theorem Program.Runs.flatten_execution {p : Program} {input output : Word} {t : Nat}
    (h : p.Runs input t output) :
    ∃ u, t = u + p.switches ∧ p.flatten.Runs (p.flatten.initial input) u output := by
  induction h with
  | primitive h => exact ⟨_,rfl,h⟩
  | «then» hleft hright ihl ihr =>
    obtain ⟨t,ht,hl⟩ := ihl
    obtain ⟨u,hu,hr⟩ := ihr
    exact ⟨t+u,by simp [Program.switches]; omega,Emitter.StackSequential.execute hl hr⟩

theorem Machine.Runs.unique {M : Machine} {s : Frame M} {t u : Nat} {x y : Word}
    (hx : M.Runs s t x) (hy : M.Runs s u y) : t = u ∧ x = y := by
  induction hx generalizing u y with
  | halt hstop =>
    cases hy with
    | halt _ => exact ⟨rfl,rfl⟩
    | next hstep rest => rw [hstop] at hstep; contradiction
  | next hstep rest ih =>
    cases hy with
    | halt hstop => rw [hstop] at hstep; contradiction
    | next hnext tail =>
      rw [hstep] at hnext
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hnext)
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem Program.flatten_of_halted {p : Program} {input output witness : Word} {u t : Nat}
    (hknown : p.Runs input t witness)
    (hflat : p.flatten.Runs (p.flatten.initial input) u output) :
    p.Runs input (u + p.switches) output := by
  obtain ⟨v,ht,hr⟩ := hknown.flatten_execution
  obtain ⟨rfl,rfl⟩ := hflat.unique hr
  simpa [ht] using hknown

end WidthPaper

#print axioms WidthPaper.Program.Runs.flatten_execution
#print axioms WidthPaper.Program.flatten_of_halted
