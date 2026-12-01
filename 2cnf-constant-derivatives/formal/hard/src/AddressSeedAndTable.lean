import AddressSourceFork
import AddressSortedFromSource
import DenseGateInitFromSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def gateSeedCost (L : Nat) : Nat :=
  6*(4033*L+52+(sortStepCost L L+1)*L+18*(L*(2*L+1))+(27*L+7)*(3*L))+90*L+116

def addressSeedSetup (zero : Bool) :=
  sourceFork (gateSeedFromSource zero) addressRowsMachine

def addressSeedCost (L : Nat) : Nat := 6*L+2+gateSeedCost L+addressRowsCost L

/-- Park both actual raw-input results on the same machine frame. The
left result is the coordinate count and the target-specific constant
prefix. The right result is the canonical row-key stream. -/
theorem addressSeedSetup_runs (s : SAT3) (zero : Bool) :
    ∃ t ≤ addressSeedCost s.word.length, ∃ p q,
      (addressSeedSetup zero).Run ((addressSeedSetup zero).machine.initial s.word).stack t (twoStores p q) ∧
      p 1 = marks (CanonicalTrace.source s).n++false::seedWire zero ∧
      q 1 = canonicalAddressWord s := by
  obtain ⟨a,ha,seed⟩ := gateSeedFromSource_runs s zero
  obtain ⟨b,hb,rows⟩ := addressRowsMachine_runs s
  obtain ⟨p,q,h,hp,hq⟩ := sourceFork_runs seed rows
  change a ≤ gateSeedCost s.word.length at ha
  exact ⟨6*s.word.length+2+(a+b),by unfold addressSeedCost; omega,p,q,h,hp,hq⟩

#print axioms addressSeedSetup_runs

end WidthPaper.ReductionComplete.Normalize

