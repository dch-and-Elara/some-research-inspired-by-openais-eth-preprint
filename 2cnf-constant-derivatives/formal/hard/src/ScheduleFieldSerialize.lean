import ScheduleFieldStream
import ScheduleSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

open private WidthPaper.ReductionComplete.Normalize.scalarBlank
  WidthPaper.ReductionComplete.Normalize.scalarLeft from ScheduleFieldStream

open private WidthPaper.ReductionComplete.Normalize.finishReversedWord
  WidthPaper.ReductionComplete.Normalize.finishReversedWord_runs from ScheduleSource

private def wireOut : Bank scalarWork := WidthPaper.ReductionComplete.Normalize.scalarLeft 8

def scalarWireMachine : Machine :=
  WidthPaper.ReductionComplete.Normalize.finishReversedWord emitScalarStream wireOut

def scalarSerializeMachine : Machine :=
  flatten ((Program.primitive scalarWireMachine).then (.primitive Emitter.serializer))

def scalarBudget (M count : Nat) : Nat := (23*M+16*(8*(M+1)^2+2)+15)*count+1

theorem scalarSerializeMachine_runs (xs : List Scalar) (M : Nat) (fit : ∀ n, .inr n ∈ xs → n ≤ M) :
    ∃ t ≤ 10*scalarBudget M xs.length+5,
      scalarSerializeMachine.Runs (scalarSerializeMachine.initial (scalarStream xs)) t
        (Emitter.fieldsEncode (xs.map scalarField)) := by
  let z := WidthPaper.ReductionComplete.Normalize.scalarBlank
  let fmt := xs.map scalarField
  let out := Emitter.fieldsWire fmt
  let q := @twoStores 12 FinalHard.unaryField.work (scalarStore [] out.reverse) z
  obtain ⟨u,hu,steps⟩ := emitScalarStream_runs xs [] M fit
  rw [List.append_nil] at steps
  have enter : (emitScalarStream.machine.initial (scalarStream xs)).stack =
      twoStores (scalarStore (scalarStream xs) []) z := by
    rw [← twoStores_initial (Block.skip : Block 12) emitScalarStream]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [← enter] at steps
  have read : q wireOut = out.reverse := (twoStores_left (scalarStore [] out.reverse) z 8).trans rfl
  have no₀ : wireOut ≠ 0 := by decide
  have no₁ : wireOut ≠ 1 := by decide
  obtain ⟨v,hv,run⟩ := @WidthPaper.ReductionComplete.Normalize.finishReversedWord_runs
    scalarWork emitScalarStream wireOut no₁ no₀ (scalarStream xs) out q u steps read
  obtain ⟨r,hr,final⟩ := Emitter.serializer_run fmt
  have runtime := Program.Runs.then (.primitive run) final
  obtain ⟨t,ht,last⟩ := flatten_runs runtime
  have grow := grow_on_bank steps wireOut
  change (q wireOut).length ≤ ((emitScalarStream.machine.initial (scalarStream xs)).stack wireOut).length+u at grow
  rw [read,List.length_reverse,show (emitScalarStream.machine.initial (scalarStream xs)).stack wireOut = [] from rfl,
    List.length_nil,Nat.zero_add] at grow
  change r ≤ 3*out.length+2 at hr
  change u ≤ scalarBudget M xs.length at hu
  exact ⟨t,by omega,last⟩

#print axioms scalarSerializeMachine_runs

end WidthPaper.ReductionComplete.Normalize

