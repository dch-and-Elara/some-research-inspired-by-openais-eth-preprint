import ValidCheck

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedStream)
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000

theorem source_sizes (x : Raw2CNF) :
    let cs := x.clauses.map (List.map recordOf)
    (signedStream cs).length ≤ 2*x.word.length ∧ (StackHeader.payload x.n).length ≤ x.word.length ∧
    (StackHeader.payload x.budget).length ≤ x.word.length ∧ lastCount (keysOf cs) ≤ 2*x.word.length := by
  intro cs
  have body : (x.clauses.flatMap (listWord literalWord)).length ≤ x.word.length := by
    simp only [Raw2CNF.word,listWord,List.length_append]
    omega
  have bound := (BodyMachine.signedStream_length x.clauses).trans (Nat.mul_le_mul_left _ body)
  have sizes (n : Nat) : (StackHeader.payload n).length ≤ (natWord n).length := by
    rw [← numberWord_payload]
    simp [numberWord]
  have hn := sizes x.n
  have hk := sizes x.budget
  have used (ks : List Word) : lastCount ks ≤ (OccurrenceBank.keysWord ks).length := by
    induction ks with
    | nil => rfl
    | cons a ks ih =>
      have ne : 0 < (StackLookup.field a).length := by cases a <;> simp [StackLookup.field]
      simp only [lastCount,OccurrenceBank.keysWord,List.flatMap_cons,List.length_append] at ih ⊢
      split <;> omega
  refine ⟨bound,?_,?_,(used _).trans ((occurrence_size cs).trans bound)⟩ <;>
    simp only [Raw2CNF.word,List.length_append] <;> omega

theorem payload_value (n : Nat) : readDigits 0 (StackHeader.payload n) = n := toDigits_read n

theorem used_fits (x : Raw2CNF) : lastCount (keysOf (x.clauses.map (List.map recordOf))) ≤
    readDigits 0 (StackHeader.payload x.n) := by
  rw [lastCount_used,payload_value]
  simpa using Finset.card_le_univ x.used

theorem shortcut_run (x : Raw2CNF) (two : x.ReadTwo) (unused : x.used.card < x.n) (positive : 0 < x.budget) :
    ∃ t ≤ 300*(x.word.length+2)^2, (front false).Runs x.word t (rawWire false x.word) := by
  let cs := x.clauses.map (List.map recordOf)
  let n := StackHeader.payload x.n
  let k := StackHeader.payload x.budget
  obtain ⟨a,ha,g,parse,res⟩ := parser_call x.word
  rw [readNumbers_encoded] at res
  obtain ⟨cnt,rfl⟩ := res
  change Exec _ _ a (ready n k cnt cs) at parse
  have kt : ∀ v, (keysOf cs).count v ≤ 2 := by simpa only [cs,keysOf_records] using (StackRawKeys.readTwo_iff x).mp two
  obtain ⟨u,hu,check⟩ := checked_records n k cnt cs kt
  obtain ⟨v,hv,rem,choose⟩ := check_eligibility n k cnt cs (used_fits x)
  let r := beforeChoice n k cnt cs rem
  let bits := Budget.input (StackHeader.payload 1) [eventNumber (.forget 0)]
  have pos : lastCount (keysOf cs) < readDigits 0 n ∧ 0 < readDigits 0 k := by
    simpa only [cs,n,k,lastCount_used,payload_value] using And.intro unused positive
  have tst : shortcut false (tops r) = true := by rw [shortcut_exact]; simp [pos]
  obtain ⟨s,con,post⟩ := constant_wire bits r
  have chosen := exe_yes (shortcut false) (constantWire bits) (erase other ++ scheduleAll ++ finishWire) tst con
  have good : one tokens (tops (verifiedRecords n k cnt cs)) = true := rfl
  have checked := exe_yes (one tokens) _ (constantWire (Budget.input (StackHeader.payload 0) [])) good (exe_append choose chosen)
  have valid := exe_append check checked
  have enter : one ok (tops (ready n k cnt cs)) = true := rfl
  have full : Exec (code false) ((runMachine (code false)).initial x.word).stack
      (a+(1+(u+(1+(v+(1+bits.length+1))+1))+1)) s :=
    exe_append parse (exe_yes _ _ _ enter valid)
  have final := exec_program full
  have raw : s 1 = rawWire false x.word := by
    change s output = _
    rw [post]
    have out : r output = [] := rfl
    rw [out,List.append_nil]
    have tw := (numReadTwo_spec x).mpr two
    simp [rawWire,readNumbers_encoded,tw,lastCount_used,payload_value,unused,positive,bits]
  rw [raw] at final
  have bitLen : bits.length = 7 := rfl
  obtain ⟨size,nsize,ksize,counts⟩ := source_sizes x
  change (signedStream cs).length ≤ 2*x.word.length at size
  change n.length ≤ x.word.length at nsize
  change k.length ≤ x.word.length at ksize
  change lastCount (keysOf cs) ≤ 2*x.word.length at counts
  have sq := Nat.pow_le_pow_left size 2
  have prod := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 6 nsize) 7) counts
  exact ⟨_,by nlinarith [Nat.zero_le (x.word.length^2)],final⟩

/-- A positive-budget unused variable supplies the false target. Both
the shortcut encoding and the final bit come from the original program. -/
theorem shortcut_answer (x : Raw2CNF) (two : x.ReadTwo) (unused : x.used.card < x.n) (positive : 0 < x.budget) :
    ∃ b : Bool, (b = true ↔ RawReadTwoLanguage (bit false) x.word) ∧
      ∃ t ≤ (24*2360^2+301)*(x.word.length+2)^2, (solver false).Runs x.word t [b] := by
  obtain ⟨a,ha,first⟩ := shortcut_run x two unused positive
  obtain ⟨b,ok,t,ht,back⟩ := backend_runs_reference false x.word
  refine ⟨b,ok,a+1+t,?_,.then first back⟩
  rw [Nat.add_mul]
  have h : 0 < (x.word.length+2)^2 := by positivity
  omega

#print axioms shortcut_run
#print axioms shortcut_answer
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
