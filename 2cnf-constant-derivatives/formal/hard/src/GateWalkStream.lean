import GateWalk
namespace WidthPaper.FinalHard.RawTableau.GateWalk
open WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.StackWire
open Paper7.WordSimulation.MultiTape Paper7.WordSimulation.MultiTape.RelativeSSA
open WidthPaper.Emitter GateFields Resident
open Paper7.ReductionLanguages (PolyBound)
set_option autoImplicit false
set_option maxHeartbeats 1200000

def rest : Block Work := loop (nonempty (addrBank (localBank 0))) step

theorem fullWalk (w m j : Nat) (gs : List Gate) (out pins : Word) (N : Nat)
    (fit : w≤N ∧ m≤N) (endAt : j+gs.length≤m) (coords : ∀g∈gs,g.x≤N ∧ g.y≤N) :
    ∃ t ≤ (stepFee N+1)*gs.length+1,
      rest.Run (pack (clean w m j (gs.flatMap CompactGate.encodedGate) out pins)) t
        (pack (clean w m (j+gs.length) [] ((fieldsWire (gateFieldStream w m j gs)).reverse++out) pins)) := by
  induction gs generalizing j out with
  | nil =>
    have halt : nonempty (addrBank (localBank 0)) (tops (pack (clean w m j [] out pins)))=false := by
      unfold nonempty tops pack addrBank localBank; rw [twoStores_left,twoStores_left];rfl
    exact ⟨1,by simp,by simpa only [rest,List.flatMap_nil,List.length_nil,Nat.add_zero,
      gateFieldStream,fieldsWire,List.reverse_nil,List.nil_append] using loop_done (B:=step) halt⟩
  | cons g gs ih =>
    have whole : j+(gs.length+1) ≤ m := endAt
    have coord := coords g List.mem_cons_self
    let bs := gs.flatMap CompactGate.encodedGate
    let o := (fieldsWire (gateFields w m j g)).reverse++out
    obtain ⟨t,ht,a⟩ := step_runs w m j g bs out pins N (by omega) ⟨fit.1,fit.2,coord⟩
    obtain ⟨u,hu,b⟩ := ih (j+1) o (by omega) (fun g h => coords g (List.mem_cons_of_mem _ h))
    have go : nonempty (addrBank (localBank 0))
        (tops (pack (clean w m j (CompactGate.encodedGate g++bs) out pins)))=true := by
      unfold nonempty tops pack addrBank localBank; rw [twoStores_left,twoStores_left]
      change ((CompactGate.encodedGate g++bs).head?).isSome=true
      unfold CompactGate.encodedGate; cases g.x <;> rfl
    have run := loop_step go a b
    have add : j+1+gs.length=j+(g::gs).length := by simp;omega
    have reverse : (fieldsWire (gateFieldStream w m (j+1) gs)).reverse++o =
        (fieldsWire (gateFieldStream w m j (g::gs))).reverse++out := by
      simp [gateFieldStream,fieldsWire,o,List.reverse_append,List.append_assoc]
    rw [add,reverse] at run
    refine ⟨_,?_,run⟩
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem gateLength (g : Gate) :
    (CompactGate.encodedGate g).length = 2*(g.x+g.y+g.lut.val)+3 := by
  simp [CompactGate.encodedGate,CompactGate.ordinal_length];omega

theorem count_le_tape (gs : List Gate) : gs.length ≤ (gs.flatMap CompactGate.encodedGate).length := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons,List.length_append,gateLength,List.length_cons]
    omega

theorem coords_le_tape {g : Gate} {gs : List Gate} (h : g∈gs) :
    g.x ≤ (gs.flatMap CompactGate.encodedGate).length ∧ g.y ≤ (gs.flatMap CompactGate.encodedGate).length := by
  induction gs with
  | nil => simp at h
  | cons a gs ih =>
    simp only [List.flatMap_cons,List.length_append,gateLength]
    rcases List.mem_cons.mp h with rfl|mem
    · omega
    · have := ih mem;omega

theorem countCost_bound (gs : List Gate) :
    CompactGate.countCost gs ≤ 4*(gs.flatMap CompactGate.encodedGate).length+1 := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    change (gs.map CompactGate.countGateCost).sum+gs.length+1≤_ at ih
    simp only [CompactGate.countCost,List.map_cons,List.sum_cons,List.length_cons,
      List.flatMap_cons,List.length_append,gateLength,CompactGate.countGateCost]
    omega

/-- No outside bound on the largest relative gate address is supplied: both
that bound and the gate count follow from the actual bits in the tape. -/
theorem fullTape (w : Nat) (gs : List Gate) (out pins : Word) :
    let raw := gs.flatMap CompactGate.encodedGate
    let N := w+raw.length
    ∃ t ≤ (stepFee N+1)*raw.length+1,
      rest.Run (pack (clean w gs.length 0 raw out pins)) t
        (pack (clean w gs.length gs.length [] ((fieldsWire (gateFieldStream w gs.length 0 gs)).reverse++out) pins)) := by
  let raw := gs.flatMap CompactGate.encodedGate
  let N := w+raw.length
  have size := count_le_tape gs
  obtain ⟨t,ht,hr⟩ := fullWalk w gs.length 0 gs out pins N
    ⟨Nat.le_add_right ..,size.trans (Nat.le_add_left ..)⟩ (by simp)
    (fun g mem => ⟨(coords_le_tape mem).1.trans (Nat.le_add_left ..),(coords_le_tape mem).2.trans (Nat.le_add_left ..)⟩)
  exact ⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) 1),by simpa only [Nat.zero_add] using hr⟩

private theorem feePoly (p : Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Fee) : PolyBound p.eval :=
  p.polynomial

theorem stepFee_poly : PolyBound stepFee := by
  let h := PolyBound.identity
  let k := PolyBound.constant
  let a := (k 100).mul (h.add (k 1))
  let b := (k 10).mul (feePoly AddressMachine.predPrinter.fee)
  let c := (k 5).mul (feePoly AddressMachine.outPrinter.fee)
  let n := (k 2).mul h
  let r := (k 28).mul (((k 18).mul n).add ((k 16).mul (((k 8).mul ((n.add (k 1)).pow 2)).add (k 2))) |>.add (k 8))
  exact ((((a.add b).add c).add r).add (k 100))

end WidthPaper.FinalHard.RawTableau.GateWalk
#print axioms WidthPaper.FinalHard.RawTableau.GateWalk.fullTape
#print axioms WidthPaper.FinalHard.RawTableau.GateWalk.stepFee_poly
