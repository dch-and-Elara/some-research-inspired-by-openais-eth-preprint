import ScheduleTruthStream

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler FinalHard.Blocks StackWire

private def outputPinRows : Block 12 :=
  (assignBank 5 2 9).seq ((assignBank 6 5 9).seq
    ((writeTruthRows [[(2,true)]]).seq ((assignBank 2 5 9).seq (clear 2))))

def emitTruthTable : Block 12 := emitRowsForGates.seq outputPinRows

private theorem outputPinRows_runs (rows : Word) (fresh target M : Nat)
    (hf : fresh ≤ M) (ht : target ≤ M) :
    ∃ t ≤ 55*M+41, outputPinRows.Run (truthStreamStore [] rows fresh target) t
      (truthStreamStore [] ((numericRowWire [(target,true)]).reverse++rows) fresh target) := by
  let s := truthStreamStore [] rows fresh target
  let a := put s 2 (marks fresh)
  let b := put a 5 (marks target)
  let wire := (numericRowWire [(target,true)]).reverse++rows
  let c := put b 8 wire
  let d := put c 5 (marks fresh)
  have A := assignBank_runs (5 : Bank 12) 2 9 (by decide) (by decide) (by decide) s rfl
  simp only [show s 5 = marks fresh from rfl,show s 2 = [] from rfl,marks_len,List.length_nil] at A
  have B := assignBank_runs (6 : Bank 12) 5 9 (by decide) (by decide) (by decide) a rfl
  simp only [show a 6 = marks target from rfl,show a 5 = marks fresh from rfl,marks_len] at B
  have fit (j : Fin 3) : (![0,0,target] : Fin 3 → Nat) j ≤ M := by
    fin_cases j
    · exact Nat.zero_le M
    · exact Nat.zero_le M
    · exact ht
  obtain ⟨u,hu,R⟩ := writeTruthRows_runs [[(2,true)]] (![0,0,target]) b
    (by intro j; fin_cases j <;> rfl) rfl rfl M fit (by simp)
  have write : (writeTruthRows [[(2,true)]]).Run b u c := by
    simpa only [numericCNFWire,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,show b 8 = rows from rfl,c,wire] using R
  have D := assignBank_runs (2 : Bank 12) 5 9 (by decide) (by decide) (by decide) c rfl
  simp only [show c 2 = marks fresh from rfl,show c 5 = marks target from rfl,marks_len] at D
  have E := clear_run (2 : Bank 12) d
  rw [show d 2 = marks fresh from rfl,marks_len] at E
  have out : put d 2 [] = truthStreamStore [] wire fresh target := by
    funext j
    fin_cases j <;> rfl
  rw [out] at E
  have all := Block.seq_run A (Block.seq_run B (Block.seq_run write (Block.seq_run D E)))
  change u ≤ (24*M+25)*1+1 at hu
  exact ⟨_,by omega,all⟩

theorem emitTruthTable_runs (net : Emitter.ScheduledNet) (M : Nat)
    (fit : net.inputs+net.gates.size ≤ M) (out : net.output ≤ M)
    (args : ∀ g ∈ net.gates.toList, gateOperandA g ≤ M ∧ gateOperandB g ≤ M) :
    ∃ t ≤ (110*M+167)*net.gates.size+55*M+42,
      emitTruthTable.Run (truthStreamStore (gateStream net.gates.toList) [] net.inputs net.output) t
        (truthStreamStore [] ((numericCNFWire (FinalEmitter.scheduledRawRows net)).reverse)
          (net.inputs+net.gates.size) net.output) := by
  obtain ⟨u,hu,first⟩ := emitRowsForGates_runs net.gates.toList [] net.inputs net.output M
    (by simpa only [Array.length_toList] using fit) args
  simp only [List.append_nil,Array.length_toList] at first hu
  let rows := rowsForGates net.gates.toList net.inputs
  obtain ⟨v,hv,second⟩ := outputPinRows_runs (numericCNFWire rows).reverse (net.inputs+net.gates.size) net.output M fit out
  have all := Block.seq_run first second
  refine ⟨u+v,by omega,?_⟩
  have word : (numericRowWire [(net.output,true)]).reverse ++ (numericCNFWire rows).reverse =
      (numericCNFWire (FinalEmitter.scheduledRawRows net)).reverse := by
    rw [← rowsForGates_exact]
    simp only [rows,numericCNFWire,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.reverse_append]
  rwa [word] at all

#print axioms emitTruthTable_runs

end WidthPaper.ReductionComplete.Normalize
