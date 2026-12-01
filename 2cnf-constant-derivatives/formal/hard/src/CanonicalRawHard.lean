import VerifiedRawShell
import GateFramingBudget
namespace WidthPaper.FinalHard.RawTableau
open WidthPaper.VII WidthPaper.Emitter WidthPaper.ReductionComplete.Normalize Blocks
open Paper7.ReductionLanguages (PolyBound Verifier)
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- All source-dependent charges of the actual decoder are polynomial in the
finite packet it was handed; in particular neither the output port nor the
gate-coordinate addressing is assumed as a free input. -/
theorem exactPrice_le_packetBudget (V : Verifier) (C d : Nat) (x : Word) :
    Shell.price V C d x ≤ Framing.budget V (CompactGate.packet V C d x).length := by
  let w:=tableauWidth C d x
  let gs:=GateSeed.rawGates V w
  let m:=gs.length
  let f:=Shell.fileFor V C d x
  let N:=(CompactGate.packet V C d x).length
  have space : N=w+1+f.length := by
    change (preludeWord C d x ++ f).length=w+1+f.length
    rw [List.length_append,prelude_length];rfl
  have pins : (known x).length=x.length+1+x.length := by
    simp only [known,List.length_append,List.length_cons,marks_len];omega
  have ws : w=(known x).length+width C d x := rfl
  have mh : m≤f.length := GateWalk.count_le_tape gs
  have cost := GateWalk.countCost_bound gs
  have oa := GateFields.addr_le w m m (Framing.specOffset V w) (le_refl m)
  have bound := Framing.budget_covers V N (width C d x) x.length w m (known x).length f.length
    (CompactGate.countCost gs) (GateFields.addr w m m (Framing.specOffset V w))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) cost oa
  simpa only [Shell.price,Shell.stageFee,Nat.add_assoc] using bound

/-- Unconditional byte-generating form of the source reduction. The quantified
verifier is exactly the project's raw Turing-machine NP language definition;
the same fixed ordinary program constructs every bounded canonical SAT3 field. -/
theorem rawNP_canonicalSATFieldHard : CanonicalSATFieldHard := by
  intro L np
  obtain ⟨V,C,d,rep⟩ := originalNP_preparedFormula np
  obtain ⟨k,raw⟩ := CompactGate.rawWriter_runs V C d
  have B := ((PolyBound.constant 4).mul (Framing.budget_poly V)).add (PolyBound.constant 1)
  obtain ⟨E,hE⟩ := poly_to_pow B
  have base := PolyBound.identity.add (PolyBound.constant 2)
  have a := base.pow k
  have b := (a.add (PolyBound.constant 2)).pow E
  obtain ⟨D,cap⟩ := poly_to_pow ((a.add (PolyBound.constant 1)).add b)
  refine ⟨preparedFormula V C d,
    .then (CompactGate.rawWriter V C d) (.primitive (Shell.finish V).machine),D,?_,rep⟩
  intro x
  obtain ⟨t,ht,ex⟩ := raw x
  obtain ⟨u,hu,eu⟩ := Shell.suffix_runs V C d x
  have length := ex.output_length_le.trans ht
  let N:=(CompactGate.packet V C d x).length
  have fee := exactPrice_le_packetBudget V C d x
  have capE : 4*Framing.budget V N+1≤(N+2)^E := hE N
  have h : u≤(N+2)^E := (hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 fee) 1)).trans capE
  refine ⟨t+1+u,?_,.then ex eu⟩
  apply le_trans _ (cap x.length)
  change t+1+u ≤ (x.length+2)^k+1+((x.length+2)^k+2)^E
  exact Nat.add_le_add (Nat.add_le_add_right ht 1) (h.trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right length 2) E))

end WidthPaper.FinalHard.RawTableau
#print axioms WidthPaper.FinalHard.RawTableau.exactPrice_le_packetBudget
#print axioms WidthPaper.FinalHard.RawTableau.rawNP_canonicalSATFieldHard
