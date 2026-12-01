import SignedPrelude

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift CNFTrace CNFCompiler FinalTail Emitter

private def headStage₁ {d : Nat} (P : Block d) : Block (d+14) :=
  @liftBlock d (d+14) (firstBanks d 12) P
private def headStage₂ {d : Nat} (P : Block d) : Block (d+14+14) :=
  @liftBlock (d+14) (d+14+14) (firstBanks (d+14) 12) (headStage₁ P)
private def headStage₃ {d : Nat} (P : Block d) : Block (d+14+14+14) :=
  @liftBlock (d+14+14) (d+14+14+14) (firstBanks (d+14+14) 12) (headStage₂ P)
private def headStage₄ {d : Nat} (P : Block d) : Block (headerRingWork d) :=
  @liftBlock (d+14+14+14) (headerRingWork d) (firstBanks (d+14+14+14) 16) (headStage₃ P)

private theorem headStage₄_runs {d : Nat} (P : Block d) (R : Block (headerRingWork d))
    (w : Word) (q : Store d) (t : Nat) (h : P.Run (P.machine.initial w).stack t q) :
    let a : Store 12 := fun _ => []
    let b : Store 16 := fun _ => []
    (headStage₄ P).Run (R.machine.initial w).stack t
      (@twoStores (d+14+14+14) 16
        (@twoStores (d+14+14) 12 (@twoStores (d+14) 12 (@twoStores d 12 q a) a) a) b) := by
  dsimp only
  let a : Store 12 := fun _ => []
  let b : Store 16 := fun _ => []
  have A := @lift_first_run d 12 P _ q t a h
  rw [@twoStores_initial d 12 P (headStage₁ P) w] at A
  have B := @lift_first_run (d+14) 12 (headStage₁ P) _ _ t a A
  rw [@twoStores_initial (d+14) 12 (headStage₁ P) (headStage₂ P) w] at B
  have C := @lift_first_run (d+14+14) 12 (headStage₂ P) _ _ t a B
  rw [@twoStores_initial (d+14+14) 12 (headStage₂ P) (headStage₃ P) w] at C
  have D := @lift_first_run (d+14+14+14) 16 (headStage₃ P) _ _ t b C
  rw [@twoStores_initial (d+14+14+14) 16 (headStage₃ P) R w] at D
  exact D

def rawSignedPrelude (z : Bool) (g : Nat) : Block (headerRingWork (liveDegreeWork z)) :=
  let d := liveDegreeWork z
  let N := liveOldBank z (positiveLiveDim z 12)
  let K := liveOldBank z (positiveLiveDim z 13)
  let Δ := degreeAtBank (positiveLiveDataWork z)
  @Block.seq (headerRingWork d) (@headStage₄ d (livePositiveDegreeBlock z))
    (@signedPreludeAfter d N Δ K (max 3 g) z)

def rawSignedPreludeBudget (L : Nat) (z : Bool) (g : Nat) : Nat :=
  liveDegreeBudget L z+headerRingCost (max 3 g) (L+liveDegreeBudget L z)

theorem rawSignedPreludeBudget_poly (z : Bool) (g : Nat) :
    StepPolynomial (fun L => rawSignedPreludeBudget L z g) :=
  (liveDegreeBudget_poly z).add (headerRingCost_poly (max 3 g)
    (StepPolynomial.identity.add (liveDegreeBudget_poly z)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- One actual run from the original live canonical SAT3 word through the
positive graph, its degree sweep, and the signed headers and ring clauses.
The subsequent matching and decomposition emission are separate. -/
theorem rawSignedPrelude_runs (s : SAT3) (z : Bool) (g : Nat)
    (live : CNFTrace.live (CanonicalTrace.source s)) :
    ∃ x : PathInstance, checkedEmitter (CanonicalTrace.prune s) z false = some x ∧
      ∃ p : x.ValidPath,
      let d := liveDegreeWork z
      let k := d+14+14+14
      let E := ordered (oldEdges x) (oldBagsOf x) (oldBagsOf_cover x p)
      let B := fixedStride (max 3 g)*SignedLift.maxDegree E
      ∃ t ≤ rawSignedPreludeBudget s.word.length z g, ∃ q : Store (headerRingWork d),
        (rawSignedPrelude z g).Run ((rawSignedPrelude z g).machine.initial s.word).stack t q ∧
        q (firstBanks k 16 (headerRingCopies d)) = marks B ∧
        q (firstBanks k 16 (signedVertexBank d)) = marks (x.n*B) ∧
        q (firstBanks k 16 (signedBudgetBank d)) = marks (if z then B*x.budget else x.n*B-x.n+x.budget) ∧
        q (ringSeriesBank k) = (numericCNFWire (allRingRows B x.n 0)).reverse ∧
        q (preludeOriginal d (liveOldBank z (positiveLiveBags z))) =
          (bagTable (x.bags.map (List.map Fin.val))).reverse ∧
        q (preludeOriginal d (liveNumericEdges z)) =
          positiveRowsWire ((oldEdges x).map fun e => (e.1.val,e.2.val)) := by
  obtain ⟨x,check,t,ht,q,A,n,K,bags,edges,degree⟩ := livePositiveDegreeBlock_runs s z live
  let p := (checkedEmitter_sound check).1
  let E := ordered (oldEdges x) (oldBagsOf x) (oldBagsOf_cover x p)
  let Δ := SignedLift.maxDegree E
  let d := liveDegreeWork z
  let U := s.word.length+liveDegreeBudget s.word.length z
  let nBank := liveOldBank z (positiveLiveDim z 12)
  let kBank := liveOldBank z (positiveLiveDim z 13)
  let dBank := degreeAtBank (positiveLiveDataWork z)
  have cap (j : Bank d) : (q j).length ≤ U := by
    have h := grow_on_bank A j
    refine h.trans (Nat.add_le_add ?_ ht)
    change (if j.val = 0 then s.word else []).length ≤ s.word.length
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have capN : x.n ≤ U := by
    have h := cap nBank
    change (q nBank).length ≤ U at h
    rw [show q nBank = marks x.n from n,marks_len] at h
    exact h
  have capK : x.budget ≤ U := by
    have h := cap kBank
    change (q kBank).length ≤ U at h
    rw [show q kBank = marks x.budget from K,marks_len] at h
    exact h
  have readD : q dBank = marks Δ := degree p
  have capD : Δ ≤ U := by
    have h := cap dBank
    change (q dBank).length ≤ U at h
    rw [readD,marks_len] at h
    exact h
  have first := @headStage₄_runs d (livePositiveDegreeBlock z) (rawSignedPrelude z g) s.word q t A
  obtain ⟨v,hv,out,V,copies,vertices,budget,rings,keep⟩ := signedPreludeAfter_runs
    q nBank dBank kBank x.n Δ x.budget (max 3 g) U z n readD K ⟨capN,capD,capK⟩
  have run := @Block.seq_run (headerRingWork d) (@headStage₄ d (livePositiveDegreeBlock z))
    (@signedPreludeAfter d nBank dBank kBank (max 3 g) z) _ _ out t v first V
  exact ⟨x,check,p,t+v,Nat.add_le_add ht hv,out,run,copies,vertices,budget,rings,
    (keep _).trans bags,(keep _).trans edges⟩

#print axioms rawSignedPreludeBudget_poly
#print axioms rawSignedPrelude_runs

end WidthPaper.ReductionComplete.Normalize
