import DenseInputClause

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.DenseInput

open FinalHard.Blocks ReadTwo FrameLoad

def emitClauses : Block 5 := Block.loop (nonempty 0) clause

/-- Legal SAT3 payloads end exactly at the boundary of their last clause.
Even an empty clause consumes its explicit arity field. -/
theorem clauses_runs {n : Nat} (base : Store 5) (cs : List (List (Literal n)))
    (ok : ∀ c ∈ cs, c.length ≤ 3) (acc : Word) :
    ∃ t ≤ 13*(cs.flatMap (listWord literalWord)).length+1,
      emitClauses.Run (view base (cs.flatMap (listWord literalWord)) acc [] []) t
        (view base [] ((records cs).reverse++acc) [] []) := by
  induction cs generalizing acc with
  | nil => exact ⟨1,by simp,Block.loop_done rfl⟩
  | cons c cs ih =>
    let tail := cs.flatMap (listWord literalWord)
    obtain ⟨t,ht,hr⟩ := clause_runs base c (ok c (by simp)) tail acc
    obtain ⟨u,hu,loop⟩ := ih (fun d h => ok d (by simp [h])) ((clauseRecord c).reverse++acc)
    have size : 1 ≤ (listWord literalWord c).length := by
      simp [listWord,natWord]; omega
    have cond : nonempty 0 (tops (view base (listWord literalWord c ++ tail) acc [] [])) = true := by
      cases h : listWord literalWord c with
      | nil => simp [h] at size
      | cons a as => rfl
    have run := Block.loop_step (cond := nonempty 0) cond hr loop
    refine ⟨t+u+1,?_,?_⟩
    · simp only [List.flatMap_cons,List.length_append]
      omega
    · simpa only [records,List.flatMap_cons,List.reverse_append,List.append_assoc,tail] using run

private theorem lengthField (ds : Word) : (StackLookup.field ds).length = 2*ds.length+1 := by
  induction ds with
  | nil => rfl
  | cons b bs ih =>
    simp only [StackLookup.field,List.length_cons,ih]
    omega

private theorem literal_lengths {n : Nat} (c : List (Literal n)) :
    (c.flatMap literalRecord).length = (c.flatMap literalWord).length := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatMap_cons,List.length_append,ih,literalRecord,literalWord,List.length_cons]
    rw [lengthField]
    simp only [natWord,StackHeader.payload,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil]
    omega

theorem records_length {n : Nat} (cs : List (List (Literal n))) :
    (records cs).length ≤ (cs.flatMap (listWord literalWord)).length := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    have h : 2 ≤ (natWord c.length).length := by
      have nonempty : (StackHeader.payload c.length).length ≠ 0 := by
        have h := StackCanonical.payload_canonical c.length
        intro hz
        have hh := List.length_eq_zero_iff.mp hz
        rw [hh] at h
        contradiction
      change 2 ≤ (marks (StackHeader.payload c.length).length ++
        [false] ++ StackHeader.payload c.length).length
      simp only [marks_len,List.length_append,List.length_cons,List.length_nil]
      omega
    simp only [records,List.flatMap_cons,clauseRecord,List.length_append,arityBits,
      List.length_cons,List.length_nil,literal_lengths,listWord] at *
    omega

def decode : Block 5 :=
  loadHeaders.seq ((clear 2).seq ((clear 4).seq (emitClauses.seq (move 3 1))))

def program : Program := .primitive decode.machine

private def emptyBank : Store 5 := fun _ => []

/-- The same finite-state machine consumes every legal instance word.
The output is the complete ordered stream of source clauses and their
actual original (still sparse) binary IDs. -/
theorem encoded_runs (s : SAT3) :
    ∃ t ≤ 24*s.word.length+40, program.Runs s.word t (records s.clauses) := by
  let cells := s.clauses.flatMap (listWord literalWord)
  let cd := StackHeader.payload s.clauses.length
  let base := put emptyBank 5 (StackHeader.payload s.n)
  obtain ⟨t,ht,head⟩ := loadHeaders_encoded s emptyBank
  have head' : loadHeaders.Run (registers emptyBank s.word [] [] []) t
      (registers base cells cd.reverse [] [true]) := by
    simpa only [base,cells,cd,emptyBank,List.append_nil] using head
  let initial := registers base cells cd.reverse [] [true]
  let afterCount := put initial 2 []
  have count := clear_run 2 initial
  have countLen : (initial 2).length = cd.length := List.length_reverse
  rw [countLen] at count
  have flag := clear_run 4 afterCount
  change (clear (k:=5) 4).Run afterCount 4 (put afterCount 4 []) at flag
  have eq : put afterCount 4 [] = view base cells [] [] [] := by
    funext i
    fin_cases i <;> rfl
  rw [eq] at flag
  obtain ⟨u,hu,rows⟩ := clauses_runs base s.clauses s.sizeClause []
  have rows' : emitClauses.Run (view base cells [] [] []) u
      (view base [] (records s.clauses).reverse [] []) := by simpa [cells] using rows
  let written := view base [] (records s.clauses).reverse [] []
  have output := move_run (k:=5) 3 1 (by decide) written
  have w₃ : written 3 = (records s.clauses).reverse := rfl
  have w₁ : written 1 = [] := rfl
  rw [w₃,w₁,List.length_reverse,List.reverse_reverse,List.append_nil] at output
  have hr := Block.seq_run head' (Block.seq_run count
    (Block.seq_run flag (Block.seq_run rows' output)))
  have init : decode.machine.initial s.word = ⟨decode.entry,registers emptyBank s.word [] [] []⟩ := by
    unfold Machine.initial
    apply congrArg (fun st : Store 5 => (⟨decode.entry,st⟩ : Frame decode.machine))
    funext j
    fin_cases j <;> rfl
  have size := records_length s.clauses
  have lengthEq : s.word.length =
      (natWord s.n).length + (natWord s.clauses.length).length + cells.length := by
    simp [SAT3.word,listWord,cells,Nat.add_assoc]
  have countFit : cd.length ≤ (natWord s.clauses.length).length := by
    simp [cd,StackHeader.payload,natWord]
  refine ⟨t+(3*cd.length+1+(4+(u+(3*(records s.clauses).length+1)))),?_,.primitive ?_⟩
  · change u ≤ 13*cells.length+1 at hu
    change (records s.clauses).length ≤ cells.length at size
    omega
  · rw [init]
    simpa only [put_here] using hr.physical

#print axioms clauses_runs
#print axioms records_length
#print axioms encoded_runs

end WidthPaper.ReductionComplete.DenseInput

