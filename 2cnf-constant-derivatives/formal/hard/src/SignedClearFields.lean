import SignedCallFrame

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def clearFields {d : Nat} (js : List (Bank d)) : Block d :=
  js.foldr (fun j p => (clear j).seq p) Block.skip

def clearedFields {d : Nat} (s : Store d) (js : List (Bank d)) : Store d :=
  fun j => if j ∈ js then [] else s j

/-- Charge the lengths of all actually erased registers. Other tape banks
are untouched, even if longer than the numeric bound supplied here. -/
theorem clearFields_runs {d : Nat} (js : List (Bank d)) (s : Store d) (U : Nat)
    (cap : ∀ j ∈ js, (s j).length ≤ U) :
    ∃ t ≤ (3*U+1)*js.length+1, (clearFields js).Run s t (clearedFields s js) := by
  induction js generalizing s with
  | nil =>
    have v : clearedFields s [] = s := by funext j; simp [clearedFields]
    rw [v]
    exact ⟨1,by simp,Block.skip_run s⟩
  | cons b bs ih =>
    let q := put s b []
    have A := clear_run b s
    have size : ∀ j ∈ bs, (q j).length ≤ U := by
      intro j hj
      by_cases eq : j=b
      · subst j
        rw [show q b = [] from put_here ..]; exact Nat.zero_le _
      · exact (show (q j).length ≤ U by
          rw [show q j = s j from put_other _ eq _]; exact cap j (List.mem_cons_of_mem _ hj))
    obtain ⟨v,hv,B⟩ := ih q size
    have e : clearedFields q bs = clearedFields s (b::bs) := by
      funext j
      by_cases a : j=b
      · subst j; simp [clearedFields,q,put_here]
      · simp [clearedFields,List.mem_cons,a,show q j = s j from put_other _ a _]
    rw [e] at B
    have c := cap b List.mem_cons_self
    refine ⟨3*(s b).length+1+v,?_,Block.seq_run A B⟩
    rw [List.length_cons,Nat.mul_succ]
    omega

#print axioms clearFields_runs
end WidthPaper.ReductionComplete.Normalize
