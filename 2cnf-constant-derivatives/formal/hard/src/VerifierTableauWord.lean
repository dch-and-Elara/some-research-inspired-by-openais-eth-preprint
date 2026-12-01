import PinnedTableauSAT

namespace WidthPaper.VII

open Paper7.WordSimulation
open Paper7.WordSimulation.MultiTape
open Paper7.WordSimulation.MultiTape.UniformTableau
open Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter (Term)
open Paper7.ReductionLanguages (Accepts Input Verifier PolyBound)
open WidthPaper.FromCircuit

set_option autoImplicit false

def verifierClock (V : Verifier) : Term 1 :=
  Fixed.polynomial V.coefficient V.degree

theorem verifierClock_eval (V : Verifier) (n : Nat) :
    (verifierClock V).eval (Fixed.values n) = V.coefficient*(n+1)^V.degree :=
  Fixed.polynomial_value V.coefficient V.degree n

def verifierTableauWord (V : Verifier) (known : Word) (width : Nat) : SAT3 :=
  pinnedTableauSAT V.decider.machine V.decider.control (verifierClock V) known width
    (.inl V.decider.accept)

/-- Pin the actual raw known, leave exactly the suffix unconstrained,
and test the actual terminal register of the same ordinary machine. -/
theorem verifierTableauWord_iff (V : Verifier) (known : Word) (width : Nat) :
    SAT3Language (verifierTableauWord V known width).word ↔
      ∃ bits : Fin width → Bool,
        Accepts V.decider ⟨known.length+width,Fin.append known.get bits⟩ := by
  unfold verifierTableauWord
  have hpin := pinnedTableauSAT_word_iff V.decider.machine V.decider.control
    (verifierClock V) known width (.inl V.decider.accept)
  dsimp only at hpin
  rw [hpin]
  apply exists_congr
  intro bits
  let input : Input := ⟨known.length+width,Fin.append known.get bits⟩
  have h := (Paper7.ReductionLanguages.clocked_answer V.decider (Accepts V.decider) _
    (Paper7.ReductionLanguages.accepts_clock V.decider _ V.halts) input).2
  change (MultiTape.run V.decider.machine (V.decider.initial input)
    ((verifierClock V).eval (Fixed.values (known.length+width)))).register V.decider.accept = true ↔ _
  rw [verifierClock_eval]
  exact h

theorem verifierTableauWord_size (V : Verifier) :
    ∃ C d : Nat, ∀ known width,
      (verifierTableauWord V known width).word.length ≤ C*(known.length+width+1)^d := by
  let M := V.decider.machine
  let ctrl := V.decider.control
  let clock := verifierClock V
  obtain ⟨C,d,h⟩ := Fixed.uniform M ctrl clock
  let U := fun n : Nat => n+4*(1+C*(n+1)^d)+4
  have hu : PolyBound U :=
    (PolyBound.identity.add ((PolyBound.constant 4).mul
      ((PolyBound.constant 1).add ⟨C,d,fun _ => le_rfl⟩))).add (PolyBound.constant 4)
  obtain ⟨A,b,hpoly⟩ :=
    (((PolyBound.constant 8).mul (hu.pow 2)).add ((PolyBound.constant 19).mul hu)).add
      (PolyBound.constant 6)
  refine ⟨A,b,fun known width => ?_⟩
  let n := known.length+width
  let col : Col V.decider.q V.decider.k 2 (Fixed.windowWidth clock n) := .inl V.decider.accept
  obtain ⟨t,ht,_,_,_,_,_,hg,hfile,_⟩ := h n
  let c := RelativeFile.selectCircuit n (Fixed.space M ctrl clock n)
    (Fixed.gates M ctrl clock n) (Fixed.port M ctrl clock n col)
  let F := pinInputs c known (Nat.le_add_right _ _)
  have hG : c.gates ≤ 1+C*(n+1)^d := by
    rw [RelativeFile.selectCircuit_gates]
    exact Nat.add_le_add_left (hg.trans (hfile.trans ht)) 1
  have hprefix : known.length ≤ n := Nat.le_add_right _ _
  have hv : F.n ≤ U n := by change n+c.gates ≤ _; dsimp [U]; omega
  have hc : F.clauses.length ≤ U n := by
    have hp := pinInputs_clause_bound c known (Nat.le_add_right _ _)
    change F.clauses.length ≤ 4*c.gates+1+known.length at hp
    dsimp [U]
    omega
  have hs := sat_word_bound F (U n) hv hc (by dsimp [U]; omega)
  change F.word.length ≤ A*(n+1)^b
  apply le_trans _ (hpoly n)
  convert hs using 1
  ring

theorem verifierTableauWord_serializer (V : Verifier) :
    ∃ C d : Nat, ∀ known width, ∃ t ≤ C*(known.length+width+1)^d,
      (Program.primitive WidthPaper.Emitter.serializer).Runs
        (WidthPaper.Emitter.fieldsWire (satFields (verifierTableauWord V known width))) t
        (verifierTableauWord V known width).word := by
  obtain ⟨C,d,h⟩ := verifierTableauWord_size V
  refine ⟨6*C+2,d,fun known width => ?_⟩
  obtain ⟨t,ht,hr⟩ := encode_run (verifierTableauWord V known width)
  refine ⟨t,ht.trans (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (h _ _)) 2) ?_),hr⟩
  rw [Nat.add_mul,Nat.mul_assoc]
  have hp : 1 ≤ (known.length+width+1)^d := Nat.pow_pos (by omega)
  omega

end WidthPaper.VII

#print axioms WidthPaper.VII.verifierTableauWord_iff
#print axioms WidthPaper.VII.verifierTableauWord_size
#print axioms WidthPaper.VII.verifierTableauWord_serializer
