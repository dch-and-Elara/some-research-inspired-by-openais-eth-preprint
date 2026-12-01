import SignedMatchingAfter
import ReductionFamilies

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift Emitter CNFTrace

abbrev rawPreWork (z : Bool) := headerRingWork (liveDegreeWork z)

def rawEdgesRead (z : Bool) : Bank (rawPreWork z) :=
  preludeOriginal (liveDegreeWork z) (liveNumericEdges z)

def rawBagsRead (z : Bool) : Bank (rawPreWork z) :=
  preludeOriginal (liveDegreeWork z) (liveOldBank z (positiveLiveBags z))

def rawCopiesRead (z : Bool) : Bank (rawPreWork z) :=
  firstBanks (liveDegreeWork z+14+14+14) 16 (headerRingCopies (liveDegreeWork z))

def rawVerticesRead (z : Bool) : Bank (rawPreWork z) :=
  firstBanks (liveDegreeWork z+14+14+14) 16 (signedVertexBank (liveDegreeWork z))

def rawBudgetRead (z : Bool) : Bank (rawPreWork z) :=
  firstBanks (liveDegreeWork z+14+14+14) 16 (signedBudgetBank (liveDegreeWork z))

abbrev rawRingsRead (z : Bool) := ringSeriesBank (liveDegreeWork z+14+14+14)

abbrev rawOrderWork (z : Bool) := hostStageWork (rawPreWork z)

def rawSortedRead (z : Bool) : Bank (rawOrderWork z) := hostOutput (rawPreWork z)

def rawOrderOuter (z : Bool) (j : Bank (rawPreWork z)) : Bank (rawOrderWork z) :=
  hostOuter (rawPreWork z) j

def rawHostLift {d : Nat} (A : Block d) : Block (hostStageWork d) :=
  liftBlock (firstBanks (d+16) 72) (liftBlock (firstBanks d 14) A)

def rawSignedOrder (z : Bool) (g : Nat) : Block (rawOrderWork z) :=
  (rawHostLift (rawSignedPrelude z g)).seq (hostOrderAfter (rawEdgesRead z) (rawBagsRead z))

def rawOrderBudget (L : Nat) (z : Bool) (g : Nat) : Nat :=
  let a := rawSignedPreludeBudget L z g
  a+hostStageBudget (L+a)

theorem rawOrderBudget_poly (z : Bool) (g : Nat) :
    StepPolynomial (fun L => rawOrderBudget L z g) :=
  (rawSignedPreludeBudget_poly z g).add (hostStageBudget_poly
    (StepPolynomial.identity.add (rawSignedPreludeBudget_poly z g)))

theorem bankLength_from_raw {d : Nat} {A : Block d} {w : Word} {t : Nat} {s : Store d}
    (r : A.Run (A.machine.initial w).stack t s) (j : Bank d) :
    (s j).length ≤ w.length+t := by
  have h := grow_on_bank r j
  have k : (((A.machine.initial w).stack) j).length ≤ w.length := by
    change (if j.val=0 then w else []).length ≤ w.length
    split
    · exact le_rfl
    · exact Nat.zero_le _
  exact h.trans (Nat.add_le_add_right k t)

private theorem rawHostLift_runs {d : Nat} {A : Block d} (B : Block (hostStageWork d))
    {w : Word} {q : Store d} {t : Nat}
    (h : A.Run (A.machine.initial w).stack t q) :
    (rawHostLift A).Run (B.machine.initial w).stack t
      (@twoStores (d+16) 72 (twoStores q (emptyStore 14)) (emptyStore 72)) := by
  let C : Block (d+16) := liftBlock (firstBanks d 14) A
  have R := lift_first_run (emptyStore 14) h
  change C.Run (twoStores (A.machine.initial w).stack (fun _ : Bank 14 => [])) t
    (twoStores q (emptyStore 14)) at R
  rw [twoStores_initial A C w] at R
  have T := lift_first_run (emptyStore 72) R
  change (rawHostLift A).Run (@twoStores (d+16) 72 (C.machine.initial w).stack (fun _ => [])) t
    (@twoStores (d+16) 72 (twoStores q (emptyStore 14)) (emptyStore 72)) at T
  rw [twoStores_initial C B w] at T
  exact T

def oldSorted (old : PathInstance) (p : old.ValidPath) : List (Fin old.n × Fin old.n) :=
  ordered (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old p)

def signedCopies (old : PathInstance) (p : old.ValidPath) (g : Nat) : Nat :=
  fixedStride (max 3 g)*SignedLift.maxDegree (oldSorted old p)

theorem signedCopies_pos {old : PathInstance} (p : old.ValidPath) (g : Nat)
    (h : old.clauses ≠ []) : 0 < signedCopies old p g := by
  apply Nat.mul_pos
  · unfold fixedStride
    omega
  · apply maxDegree_pos
    exact ordered_nonempty (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old p) (oldEdges_nonempty old h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- Same source run: reuse the raw signed prelude, count actual old bags,
and emit the frozen host-ordered edge table from those actual words. -/
theorem rawSignedOrder_runs (s : SAT3) (z : Bool) (g : Nat)
    (live : CNFTrace.live (CanonicalTrace.source s)) :
    ∃ old : PathInstance, checkedEmitter (CanonicalTrace.prune s) z false = some old ∧
      old.clauses ≠ [] ∧ ∃ p : old.ValidPath,
      let B := signedCopies old p g
      ∃ t ≤ rawOrderBudget s.word.length z g, ∃ q : Store (rawOrderWork z),
        (rawSignedOrder z g).Run ((rawSignedOrder z g).machine.initial s.word).stack t q ∧
        q (rawSortedRead z) = (positiveRowsWire (scheduledEdges old p)).reverse ∧
        q (rawOrderOuter z (rawCopiesRead z)) = marks B ∧
        q (rawOrderOuter z (rawVerticesRead z)) = marks (old.n*B) ∧
        q (rawOrderOuter z (rawBudgetRead z)) = marks (if z then B*old.budget else old.n*B-old.n+old.budget) ∧
        q (rawOrderOuter z (rawRingsRead z)) = (numericCNFWire (allRingRows B old.n 0)).reverse ∧
        q (rawOrderOuter z (rawBagsRead z)) = (bagTable (numericBags old)).reverse := by
  obtain ⟨x,ck,p,t,ht,q,A,br,vr,kr,rr,ar,er⟩ := rawSignedPrelude_runs s z g live
  obtain ⟨y,hc,cn,_,_,_,_,_⟩ := WidthPaper.ReductionComplete.positive_checked_all s z
  have ex : y = x := Option.some.inj (hc.symm.trans ck)
  have nx : x.clauses ≠ [] := ex ▸ cn
  let B := signedCopies x p g
  let U := s.word.length+rawSignedPreludeBudget s.word.length z g
  have hB : 0 < B := signedCopies_pos p g nx
  have kb (j : Bank (rawPreWork z)) : (q j).length ≤ U :=
    (bankLength_from_raw A j).trans (Nat.add_le_add_left ht _)
  have xcap : x.n ≤ U := by
    have K := kb (rawVerticesRead z)
    change q (rawVerticesRead z) = marks (x.n*B) at vr
    rw [vr,marks_len] at K
    exact (Nat.le_mul_of_pos_right _ hB).trans K
  obtain ⟨u,hu,w,R,sorted,keep⟩ := hostOrderAfter_runs q (rawEdgesRead z) (rawBagsRead z) x p
    (checkedEmitter_sound ck).2.1 U er ar ⟨kb _,kb _,xcap⟩
  have left := rawHostLift_runs (rawSignedOrder z g) A
  exact ⟨x,ck,nx,p,t+u,Nat.add_le_add ht hu,w,Block.seq_run left R,sorted,
    (keep _).trans br,(keep _).trans vr,(keep _).trans kr,(keep _).trans rr,(keep _).trans ar⟩

abbrev rawMatchWork (z : Bool) := rawOrderWork z+32

def rawMatchOut (z : Bool) : Bank (rawMatchWork z) := matchingOut (rawOrderWork z)

def rawMatchOuter (z : Bool) (j : Bank (rawOrderWork z)) : Bank (rawMatchWork z) :=
  firstBanks (rawOrderWork z) 30 j

def rawSignedMatching (z : Bool) (g : Nat) : Block (rawMatchWork z) :=
  (liftBlock (firstBanks (rawOrderWork z) 30) (rawSignedOrder z g)).seq
    (matchingAfter (rawSortedRead z) (rawOrderOuter z (rawCopiesRead z)) (fixedStride (max 3 g)))

def rawMatchBudget (L : Nat) (z : Bool) (g : Nat) : Nat :=
  let S := fixedStride (max 3 g)
  let before := rawOrderBudget L z g
  before+matchingStageBudget S (L+before+S)

theorem rawMatchBudget_poly (z : Bool) (g : Nat) :
    StepPolynomial (fun L => rawMatchBudget L z g) :=
  let S := fixedStride (max 3 g)
  (rawOrderBudget_poly z g).add (matchingStageBudget_poly S
    ((StepPolynomial.identity.add (rawOrderBudget_poly z g)).add (StepPolynomial.constant S)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
/-- Physical clause generation from the original live SAT3 bits: both
the original implication rings and the exact complete positive matching
stream exist in this very run. The bag formatter is the next stage. -/
theorem rawSignedMatching_runs (s : SAT3) (z : Bool) (g : Nat)
    (live : CNFTrace.live (CanonicalTrace.source s)) :
    ∃ old : PathInstance, checkedEmitter (CanonicalTrace.prune s) z false = some old ∧
      old.clauses ≠ [] ∧ ∃ p : old.ValidPath,
      let B := signedCopies old p g
      let S := fixedStride (max 3 g)
      ∃ t ≤ rawMatchBudget s.word.length z g, ∃ q : Store (rawMatchWork z),
        (rawSignedMatching z g).Run ((rawSignedMatching z g).machine.initial s.word).stack t q ∧
        q (rawMatchOut z) = (numericCNFWire (matchingRows (scheduledEdges old p) B S)).reverse ∧
        q (rawMatchOuter z (rawSortedRead z)) = (positiveRowsWire (scheduledEdges old p)).reverse ∧
        q (rawMatchOuter z (rawOrderOuter z (rawCopiesRead z))) = marks B ∧
        q (rawMatchOuter z (rawOrderOuter z (rawVerticesRead z))) = marks (old.n*B) ∧
        q (rawMatchOuter z (rawOrderOuter z (rawBudgetRead z))) = marks (if z then B*old.budget else old.n*B-old.n+old.budget) ∧
        q (rawMatchOuter z (rawOrderOuter z (rawRingsRead z))) = (numericCNFWire (allRingRows B old.n 0)).reverse ∧
        q (rawMatchOuter z (rawOrderOuter z (rawBagsRead z))) = (bagTable (numericBags old)).reverse := by
  obtain ⟨old,ck,hne,p,t,ht,q,A,orderedRead,copies,vertices,budget,rings,bags⟩ := rawSignedOrder_runs s z g live
  let B := signedCopies old p g
  let S := fixedStride (max 3 g)
  let E := scheduledEdges old p
  let C := s.word.length+rawOrderBudget s.word.length z g
  let U := C+S
  have grow (j : Bank (rawOrderWork z)) : (q j).length ≤ U := by
    exact ((bankLength_from_raw A j).trans (Nat.add_le_add_left ht _)).trans (Nat.le_add_right C S)
  have bc : B ≤ U := by
    have hc := grow (rawOrderOuter z (rawCopiesRead z))
    rwa [copies,marks_len] at hc
  have ncap : old.n ≤ U := by
    have nc := grow (rawOrderOuter z (rawVerticesRead z))
    rw [vertices,marks_len] at nc
    exact (Nat.le_mul_of_pos_right _ (signedCopies_pos p g hne)).trans nc
  have ordCap : (positiveRowsWire E).length ≤ U := by
    have ow := grow (rawSortedRead z)
    rwa [orderedRead,List.length_reverse] at ow
  let es := oldSorted old p
  have ll : ∀ e ∈ es, e.1 ≠ e.2 := by
    intro e he
    exact oldEdges_loopless old (checkedEmitter_sound ck).2.1 e
      ((ordered_perm (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old p)).mem_iff.mp he)
  obtain ⟨u,hu,w,R,write,keep⟩ := matchingAfter_runs q (rawSortedRead z) (rawOrderOuter z (rawCopiesRead z))
    E B S U orderedRead copies (bareEdgeIds_loopless es ll) (bareEdgeIds_fit es U ncap) ⟨ordCap,bc,Nat.le_add_left S C⟩
  have F := lift_first_run (emptyStore 30) A
  change (liftBlock (firstBanks (rawOrderWork z) 30) (rawSignedOrder z g)).Run
    (twoStores ((rawSignedOrder z g).machine.initial s.word).stack (fun _ : Bank 30 => [])) t
    (twoStores q (emptyStore 30)) at F
  rw [twoStores_initial (rawSignedOrder z g) (rawSignedMatching z g) s.word] at F
  exact ⟨old,ck,hne,p,t+u,Nat.add_le_add ht hu,w,Block.seq_run F R,write,
    (keep _).trans orderedRead,(keep _).trans copies,(keep _).trans vertices,(keep _).trans budget,
    (keep _).trans rings,(keep _).trans bags⟩

#print axioms rawSignedOrder_runs
#print axioms rawSignedMatching_runs

end WidthPaper.ReductionComplete.Normalize

