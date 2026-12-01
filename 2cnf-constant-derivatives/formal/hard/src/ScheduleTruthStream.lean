import ScheduleTruthDispatch

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler FinalHard.Blocks StackWire

def truthStreamStore (wire rows : Word) (fresh target : Nat) : Store 12 :=
  fun j => if j = 0 then wire else if j = 5 then marks fresh else if j = 6 then marks target
    else if j = 8 then rows else []

def rowStep : Block 12 :=
  readNumberedGate.seq (emitGateTruthRows.seq
    ((clear 3).seq ((clear 4).seq (changeOne 5 (.push true)))))

theorem rowStep_runs (g : Gate Nat) (tail rows : Word) (fresh target M : Nat)
    (fit : gateOperandA g ≤ M ∧ gateOperandB g ≤ M ∧ fresh ≤ M) :
    ∃ t ≤ 110*M+166, rowStep.Run (truthStreamStore (numberedGateWord g++tail) rows fresh target) t
      (truthStreamStore tail ((numericCNFWire (truthRowsNumeric g fresh)).reverse++rows) (fresh+1) target) := by
  let q := truthStreamStore (numberedGateWord g++tail) rows fresh target
  let parsed := decodedGateStore g tail q
  let newRows := (numericCNFWire (truthRowsNumeric g fresh)).reverse++rows
  let r := put (put parsed 13 []) 8 newRows
  let d := put r 3 []
  let e := put d 4 []
  obtain ⟨a,ha,read⟩ := readNumberedGate_runs g tail q
  have h₁ : gateReaderStore (numberedGateWord g++tail) q = q := by funext j; fin_cases j <;> rfl
  rw [h₁] at read
  obtain ⟨b,hb,body⟩ := emitGateTruthRows_runs g fresh parsed M fit ⟨rfl,rfl,rfl⟩ rfl ⟨rfl,rfl,rfl,rfl,rfl⟩
  have c := clear_run (3 : Bank 12) r
  have f := clear_run (4 : Bank 12) d
  rw [show r 3 = marks (gateOperandA g) from rfl,marks_len] at c
  rw [show d 4 = marks (gateOperandB g) from rfl,marks_len] at f
  have h := changeOne_run (5 : Bank 12) (.push true) e
  have out : put e 5 (StackOp.apply (.push true) (e 5)) =
      truthStreamStore tail newRows (fresh+1) target := by
    funext j
    fin_cases j <;> rfl
  rw [out] at h
  have all := Block.seq_run read (Block.seq_run body (Block.seq_run c (Block.seq_run f h)))
  rcases fit with ⟨A,B,_⟩
  exact ⟨_,by omega,all⟩

def rowsForGates : List (Gate Nat) → Nat → Emitter.RawCNF
  | [], _ => []
  | g::gs, z => truthRowsNumeric g z++rowsForGates gs (z+1)

def emitRowsForGates : Block 12 := Block.loop (nonempty 0) rowStep

theorem emitRowsForGates_runs (gs : List (Gate Nat)) (oldRows : Word) (fresh target M : Nat)
    (size : fresh+gs.length ≤ M) (fit : ∀ g ∈ gs, gateOperandA g ≤ M ∧ gateOperandB g ≤ M) :
    ∃ t ≤ (110*M+167)*gs.length+1,
      emitRowsForGates.Run (truthStreamStore (gateStream gs) oldRows fresh target) t
        (truthStreamStore [] ((numericCNFWire (rowsForGates gs fresh)).reverse++oldRows)
          (fresh+gs.length) target) := by
  induction gs generalizing oldRows fresh with
  | nil =>
    simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add,gateStream,List.flatMap_nil,rowsForGates,
      numericCNFWire,List.reverse_nil,List.nil_append,Nat.add_zero] using
      (show ∃ t ≤ 1, emitRowsForGates.Run (truthStreamStore [] oldRows fresh target) t
        (truthStreamStore [] oldRows fresh target) from ⟨1,le_rfl,Block.loop_done rfl⟩)
  | cons g gs ih =>
    obtain ⟨a,b⟩ := fit g List.mem_cons_self
    have hf : fresh ≤ M := by simp only [List.length_cons] at size; omega
    obtain ⟨u,hu,first⟩ := rowStep_runs g (gateStream gs) oldRows fresh target M ⟨a,b,hf⟩
    have fitTail : fresh+1+gs.length ≤ M := by simp only [List.length_cons] at size; omega
    obtain ⟨v,hv,rest⟩ := ih ((numericCNFWire (truthRowsNumeric g fresh)).reverse++oldRows) (fresh+1)
      fitTail (fun j hj => fit j (List.mem_cons_of_mem _ hj))
    have more : nonempty 0 (tops (truthStreamStore (numberedGateWord g++gateStream gs) oldRows fresh target)) = true := by
      cases g <;> rfl
    have exec := Block.loop_step more first rest
    have idx : fresh+1+gs.length = fresh+(g::gs).length := by simp only [List.length_cons]; omega
    rw [idx] at exec
    refine ⟨u+v+1,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · simpa only [gateStream,List.flatMap_cons,rowsForGates,numericCNFWire,List.flatMap_append,
        List.reverse_append,List.append_assoc] using exec

private theorem rowsForGates_atIndices (gs : List (Gate Nat)) (fresh : Nat) :
    rowsForGates gs fresh =
      (List.finRange gs.length).flatMap (fun j => truthRowsNumeric (gs.get j) (fresh+j.val)) := by
  induction gs generalizing fresh with
  | nil => rfl
  | cons g gs ih =>
    rw [rowsForGates,ih]
    change _ = (List.finRange (gs.length+1)).flatMap
      (fun j => truthRowsNumeric ((g::gs).get j) (fresh+j.val))
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    change truthRowsNumeric g fresh++_ = truthRowsNumeric g (fresh+0)++_
    simp only [Nat.add_zero]
    congr 1
    apply congrArg (fun f => (List.finRange gs.length).flatMap f)
    funext j
    change truthRowsNumeric (gs.get j) (fresh+1+j.val) = truthRowsNumeric (gs.get j) (fresh+(j.val+1))
    rw [show fresh+1+j.val = fresh+(j.val+1) by omega]

open private WidthPaper.Emitter.rowClauses from FunctionalEmitter in
theorem rowsForGates_exact (net : Emitter.ScheduledNet) :
    rowsForGates net.gates.toList net.inputs++[[(net.output,true)]] =
      FinalEmitter.scheduledRawRows net := by
  unfold FinalEmitter.scheduledRawRows
  rw [rowsForGates_atIndices]
  simp only [truthRows_exact,List.get_eq_getElem,Array.getElem_toList,Array.length_toList]

#print axioms emitRowsForGates_runs
#print axioms rowsForGates_exact

end WidthPaper.ReductionComplete.Normalize
