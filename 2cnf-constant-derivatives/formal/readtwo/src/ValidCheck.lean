import RawPromise
import OccurrenceExit
import UnusedTokens

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedStream)
open StackBinaryCounter (value)
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def verifiedRecords (n k cnt : Word) (cs : List NumClause) : Bank Word :=
  let r := ready n k cnt cs
  StackBlocks.set (StackBlocks.set (StackBlocks.set r records []) src (signedStream cs)) tokens
    (true::List.replicate (lastCount (keysOf cs)) true)

theorem checked_records (n k cnt : Word) (cs : List NumClause) (two : ∀ q, (keysOf cs).count q ≤ 2) :
    ∃ t ≤ 12*(signedStream cs).length^2+22*(signedStream cs).length+9,
      Exec auditedBlock (ready n k cnt cs) t (verifiedRecords n k cnt cs) := by
  let r := ready n k cnt cs
  let w := signedStream cs
  let keys := keysOf cs
  let kw := OccurrenceBank.keysWord keys
  let p := StackBlocks.set (StackBlocks.set r records []) src w
  let q := StackBlocks.set p query kw
  have rev := reverse_spec r records src (by decide)
  have s0 : r src = [] := rfl
  have r0 : r records = w.reverse := rfl
  rw [r0,s0,List.length_reverse,List.reverse_reverse,List.append_nil] at rev
  obtain ⟨u,hu,proj⟩ := project_occurrences cs p rfl rfl rfl rfl rfl
  obtain ⟨v,hv,path⟩ := OccurrenceBank.Scratch.accept_frame keys two
  have ports (j : Fin 5) : portOf occurrencePorts (occurrencePorts j) = some j := by fin_cases j <;> rfl
  have occ := exe_invoke OccurrenceBank.machine occurrencePorts q (fun _ => keeps) ports _ path (by rfl)
  have init : mounted occurrencePorts q (OccurrenceBank.machine.initial kw).stack = q := by funext j; fin_cases j <;> rfl
  change Exec _ (mounted occurrencePorts q (OccurrenceBank.machine.initial kw).stack) _ _ at occ
  rw [init] at occ
  have fin : applyOps keeps (mounted occurrencePorts q (OccurrenceBank.frame 21 []
      (true::List.replicate (lastCount keys) true) [] [] []).stack) = verifiedRecords n k cnt cs := by
    funext j
    fin_cases j <;> rfl
  rw [fin] at occ
  have sq := Nat.pow_le_pow_left (occurrence_size cs) 2
  change u ≤ 19*w.length+4 at hu
  change v ≤ 12*kw.length^2+2 at hv
  change kw.length^2 ≤ w.length^2 at sq
  refine ⟨_,?_,exe_append (exe_append rev proj) occ⟩
  change _ ≤ 12*w.length^2+22*w.length+9
  omega

theorem digitValue (ds : Word) : value ds.reverse = readDigits 0 ds := by
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds b ih =>
    rw [List.reverse_append,List.reverse_singleton,StackCanonical.readDigits_append,← ih]
    change bitNat b + 2*value ds.reverse = 2*value ds.reverse+bitNat b
    omega

def eligibleBlock := unusedCheck ++ duplicate budget tmp other ++
  loop (fun t => t other == some false) (pop other)

def beforeChoice (n k cnt : Word) (cs : List NumClause) (rem : Word) : Bank Word :=
  let r := verifiedRecords n k cnt cs
  let s := StackBlocks.set (StackBlocks.set (StackBlocks.set r tokens []) varCount rem) unusedVar
      [decide (lastCount (keysOf cs) < readDigits 0 n)]
  StackBlocks.set s other (dropZeros k.reverse)

def shortcut (target : Bool) : Test := fun t => !target && t unusedVar == some true && (t other).isSome

theorem check_eligibility (n k cnt : Word) (cs : List NumClause)
    (enough : lastCount (keysOf cs) ≤ readDigits 0 n) :
    ∃ t ≤ (6*n.length+7)*lastCount (keysOf cs)+3*n.length+9*k.length+7, ∃ rem,
      Exec eligibleBlock (verifiedRecords n k cnt cs) t (beforeChoice n k cnt cs rem) := by
  let r := verifiedRecords n k cnt cs
  let count := lastCount (keysOf cs)
  have num : r varCount = n.reverse := rfl
  have val : value (r varCount) = readDigits 0 n := digitValue n
  obtain ⟨u,hu,rem,h⟩ := unused_result r count rfl rfl (val.symm ▸ enough)
  rw [num,List.length_reverse] at hu
  rw [val] at h
  let s := StackBlocks.set (StackBlocks.set (StackBlocks.set r tokens []) varCount rem) unusedVar
      [decide (count < readDigits 0 n)]
  have budgetWord : s budget = k.reverse := rfl
  have dup := duplicate_spec s budget tmp other (by decide) (by decide) (by decide) (by rfl)
  have e : s other = [] := rfl
  rw [budgetWord,List.length_reverse,e,List.append_nil] at dup
  let a := StackBlocks.set s other k.reverse
  have ao : a other = k.reverse := rfl
  obtain ⟨v,hv,trim⟩ := trim_zeros a other
  rw [ao,List.length_reverse] at hv
  rw [ao] at trim
  have eq : StackBlocks.set a other (dropZeros k.reverse) = beforeChoice n k cnt cs rem := Function.update_idem ..
  rw [eq] at trim
  dsimp only [count] at hu
  exact ⟨_,by omega,rem,exe_append (exe_append h dup) trim⟩

theorem shortcut_exact (target : Bool) (n k cnt : Word) (cs : List NumClause) (rem : Word) :
    shortcut target (tops (beforeChoice n k cnt cs rem)) =
      (!target && decide (lastCount (keysOf cs) < readDigits 0 n ∧ 0 < readDigits 0 k)) := by
  have flag : (dropZeros k.reverse).head?.isSome = decide (0 < readDigits 0 k) := by
    apply Bool.eq_iff_iff.mpr
    have h := dropZeros_pos k.reverse
    rw [digitValue] at h
    cases eq : dropZeros k.reverse <;> simp [eq] at h ⊢ <;> omega
  change (!target && (some (decide _) : Option Bool) == some true && (dropZeros k.reverse).head?.isSome) = _
  rw [flag]
  simp [Bool.and_assoc]

#print axioms checked_records
#print axioms check_eligibility
#print axioms shortcut_exact
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
