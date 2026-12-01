import DPFinish

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false

theorem accept_cap (es : List Event) (target : Bool) (budget : Nat) :
    executableAccept es target (min budget es.length) = executableAccept es target budget := by
  apply Bool.eq_iff_iff.mpr
  simp only [executableAccept,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k,c⟩,hp,hk,hbound⟩
    exact ⟨(k,c),hp,hk,hbound.trans (Nat.min_le_left ..)⟩
  · rintro ⟨⟨k,c⟩,hp,hk,hbound⟩
    exact ⟨(k,c),hp,hk,Nat.le_min.mpr ⟨hbound,StackKey.initial_prices es _ hp⟩⟩
def cappedEvents (es : List EventCode) (budget : Nat) : Word :=
  framedEvents es (min budget es.length)

/-- The DP bank builds its own initial columns and emits the final answer.
Charging uses the input length plus a quadratic in the event count. -/
theorem dp_capped_runs (target : Bool) (es : List EventCode) (budget : Nat) :
    ∃ t ≤ (eventWord es).length + 2*es.length^2 + 6*es.length+6,
      (Program.primitive (dpMachine target)).Runs (cappedEvents es budget) t
        [executableAccept (es.map decodeEvent) target budget] := by
  let cap := min budget es.length
  have hm : cap ≤ es.length := Nat.min_le_right ..
  have run := dp_program_runs target es cap
  have hEq : executableAccept (es.map decodeEvent) target cap =
      executableAccept (es.map decodeEvent) target budget := by
    simpa [cap] using accept_cap (es.map decodeEvent) target budget
  rw [hEq] at run
  refine ⟨_, ?_, run⟩
  unfold runCharge
  have mult := Nat.mul_le_mul_left es.length hm
  rw [pow_two]
  have algebra : es.length*(2*(cap+1)+2) = 2*(es.length*cap)+4*es.length := by ring
  rw [algebra]
  omega

#print axioms accept_cap
#print axioms dp_capped_runs
end WidthPaper.ReadTwo.Complete
