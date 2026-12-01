import GateFramingPort

namespace WidthPaper.FinalHard.RawTableau.Framing
open Paper7.WordSimulation Paper7.WordSimulation.MultiTape
open WidthPaper.VII WidthPaper.Emitter WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.Normalize WidthPaper.ReadTwo WidthPaper.ReductionComplete.StackWire
open RawTableau.GateFields
open Paper7.ReductionLanguages (Verifier)
set_option autoImplicit false

/-- Exact physical contents of bank 8 when the gate loop terminates; parenthesization
reflects the reverse bank growth of the two real prefix stages. -/
def beforePost (w : Nat) (gs : List RelativeSSA.Gate) (L : Nat) (tail : Word) :=
  (fieldsWire (gateFieldStream w gs.length 0 gs)).reverse++
    ((fieldsWire (headerFields w gs.length L)).reverse++tail)

theorem all_bytes (w : Nat) (gs : List RelativeSSA.Gate) (off : Nat) (xs tail : Word) :
    (fieldsWire (trailerFields (addr w gs.length gs.length off) xs)).reverse++
      beforePost w gs xs.length tail = (fieldsWire (pinnedFields w gs off xs)).reverse++tail := by
  rw [←framed_fields]
  simp [beforePost,fieldsWire,List.reverse_append,List.append_assoc]

theorem post_all_fields (w : Nat) (gs : List RelativeSSA.Gate) (off : Nat) (xs tail : Word)
    (s : Store 12) (a : s 9=marks (addr w gs.length gs.length off)) (k : s 12=xs)
    (z : s 13=[]) (ordered : s 8=beforePost w gs xs.length tail) :
    ∃ t ≤ unitCost (addr w gs.length gs.length off)+(xs.length*(unitCost xs.length+6)+1),
      post.Run (twoStores s PhysicalFields.blank) t
        (twoStores (pinStore s [] ((fieldsWire (pinnedFields w gs off xs)).reverse++tail) xs.length)
          PhysicalFields.blank) := by
  obtain ⟨t,ht,r⟩ := post_runs s _ xs a k z
  rw [ordered,all_bytes] at r;exact ⟨t,ht,r⟩

/-- Complete ordered canonical SAT3 byte string, expressed using the actual
frozen verifier, input, port, and prefix, not an equivalent reader. The only
hypotheses are the state reached by prefix, gate loop and the address stages. -/
theorem prepared_all_bytes (V : Verifier) (C d : Nat) (x tail : Word) (s : Store 12) :
    let w := (known x).length+width C d x
    let gs := UniformTableau.Fixed.gates V.decider.machine V.decider.control (verifierClock V) w
    let off := specOffset V w
    s 9=marks (addr w gs.length gs.length off) → s 12=known x → s 13=[] →
    s 8=beforePost w gs (known x).length tail →
    ∃ t ≤ unitCost (addr w gs.length gs.length off)+
        ((known x).length*(unitCost (known x).length+6)+1),
      post.Run (twoStores s PhysicalFields.blank) t
        (twoStores (pinStore s [] ((fieldsWire (canonicalSATFields (preparedFormula V C d x))).reverse++tail)
          (known x).length) PhysicalFields.blank) := by
  dsimp only
  intro a k z ordered
  obtain ⟨t,ht,r⟩ := post_all_fields _ _ _ _ tail s a k z ordered
  rw [preparedFields_exact V C d x]
  exact ⟨t,ht,r⟩

#print axioms prepared_all_bytes
end WidthPaper.FinalHard.RawTableau.Framing
