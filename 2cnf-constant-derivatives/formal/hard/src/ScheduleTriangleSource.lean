import ScheduleTruthCost
import ScheduleTriangleLayoutWire
import ScheduleTriangleBounds

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFTrace CNFCompiler FinalHard.Blocks StackWire

private def trianglesAfter {d : Nat} (wire count : Bank d) : Block (d+28) :=
  let l := firstBanks d 26
  let r := nextBanks d 26
  let a := firstBanks 12 12
  (copyForward (l wire) (r (a 7)) (r (a 6))).seq
    ((move (r (a 7)) (r (a 0))).seq
      ((copyForward (l count) (r (a 4)) (r (a 7))).seq (liftBlock r triangleEdgeBlock)))

private theorem trianglesAfter_runs {d : Nat} (wire count : Bank d) (s : Store d)
    (w : Nat) (F : Emitter.RawCNF) (M : Nat)
    (contents : s wire = (numericCNFWire F).reverse)
    (digits : s count = marks w)
    (total : 3*(w+F.length) ≤ M)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (inside : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) :
    ∃ t ≤ 9*(numericCNFWire F).length+6*M+5+triangleEdgeBudget M,
      (trianglesAfter wire count).Run (twoStores s (fun _ : Bank 26 => [])) t
        (twoStores s
          (twoStores (crossStore [] (triangleCrossWire w F) 0)
            (triangleStore 0 (w+F.length) (triangleInternalWire w F)))) := by
  let a := firstBanks 12 12
  let l := firstBanks d 26
  let r := nextBanks d 26
  let empty : Store 12 := fun _ => []
  let blank : Store 26 := twoStores empty empty
  let t := put blank (a 7) (numericCNFWire F).reverse
  let b := put blank (a 0) (numericCNFWire F)
  let c := put b (a 4) (marks w)
  have diff₁ : r (a 7) ≠ r (a 6) := fun h => (by decide : (7 : Bank 12) ≠ 6) (a.injective (r.injective h))
  have diff₂ : r (a 0) ≠ r (a 7) := fun h => (by decide : (0 : Bank 12) ≠ 7) (a.injective (r.injective h))
  have P := copyForward_runs (l wire) (r (a 7)) (r (a 6)) (bank_groups_disjoint _ _)
    (bank_groups_disjoint _ _) diff₁ (twoStores s blank) ((twoStores_right s blank _).trans rfl)
  dsimp only [l,r] at P
  simp only [twoStores_left,twoStores_right,twoStores_put_next,contents,List.length_reverse,
    show blank (a 7) = [] from rfl,List.append_nil] at P
  have A := move_run (r (a 7)) (r (a 0)) diff₂ (twoStores s t)
  dsimp only [r] at A
  simp only [twoStores_right,twoStores_put_next,show t (a 7) = _ from put_here ..,
    show t (a 0) = [] from rfl,List.reverse_reverse,List.length_reverse,List.append_nil] at A
  have tmp : put t (a 7) [] = blank := by
    change put (put blank (a 7) _) (a 7) [] = blank
    rw [put_again,← show blank (a 7) = [] from rfl,put_same]
  rw [tmp] at A
  have E : b (a 7) = [] := rfl
  have D : r (a 4) ≠ r (a 7) := fun eq => (by decide : (4 : Bank 12) ≠ 7)
    (a.injective (r.injective eq))
  have B := copyForward_runs (l count) (r (a 4)) (r (a 7))
    (bank_groups_disjoint _ _) (bank_groups_disjoint _ _) D (twoStores s b)
    ((twoStores_right s b _).trans E)
  dsimp only [l,r] at B
  simp only [twoStores_left,twoStores_right,twoStores_put_next,digits,marks_len,
    show b (a 4) = [] from rfl,List.append_nil] at B
  have eq : c = twoStores (crossStore (numericCNFWire F) [] w) empty := by
    dsimp only [c,b,blank,a]
    rw [twoStores_put_first,twoStores_put_first]
    congr 1
    funext j
    fin_cases j <;> rfl
  change (copyForward (l count) (r (a 4)) (r (a 7))).Run (twoStores s b) _ (twoStores s c) at B
  rw [eq] at B
  obtain ⟨u,hu,C⟩ := triangleEdgeBlock_runs w F M total short inside
  have p : w ≤ M := by omega
  have all := Block.seq_run P (Block.seq_run A (Block.seq_run B (lift_next_run s C)))
  have emptyForm : blank = (fun _ : Bank 26 => []) := by
    funext j
    unfold blank twoStores
    split <;> rfl
  rw [emptyForm] at all
  exact ⟨_,by omega,all⟩

def triangleSourceBlock (zero : Bool) : Block (rawRowsWork zero+26+2) :=
  let d := rawRowsWork zero
  let a := nextBanks (entryWork zero+62) 12
  (liftBlock (firstBanks d 26) (rawRowsBlock zero)).seq (trianglesAfter (a 8) (a 5))

def triangleRowsTape (zero : Bool) : Bank (rawRowsWork zero) := nextBanks (entryWork zero+62) 12 8

def triangleWiresCount (zero : Bool) : Bank (rawRowsWork zero) := nextBanks (entryWork zero+62) 12 5

def triangleSourceBudget (L : Nat) (zero : Bool) : Nat :=
  let M := 15*gateOrdinalEnvelope L+3
  rawRowsBudget L zero+9*rawRowsBudget L zero+6*M+5+triangleEdgeBudget M

set_option maxHeartbeats 3000000 in
/-- The raw SAT word reaches both physical edge words of the base graph.
This endpoint retains the two edge sections separately. -/
theorem triangleSourceBlock_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s))
    (pos : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    ∃ t ≤ triangleSourceBudget s.word.length zero, ∃ z : Store (rawRowsWork zero),
      (triangleSourceBlock zero).Run ((triangleSourceBlock zero).machine.initial s.word).stack t
        (@twoStores (rawRowsWork zero) 26 z (twoStores (crossStore [] (triangleCrossWire w F) 0)
          (triangleStore 0 (w+F.length) (triangleInternalWire w F)))) ∧
        z (triangleRowsTape zero) = (numericCNFWire F).reverse ∧ z (triangleWiresCount zero) = marks w := by
  dsimp only
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
  let n := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let wire := numericCNFWire F
  let a := nextBanks (entryWork zero+62) 12
  let M := 15*gateOrdinalEnvelope s.word.length+3
  obtain ⟨u,hu,z,run⟩ := rawRowsBlock_runs s zero live pos
  let s₁ := truthStreamStore [] wire.reverse n net.output
  let q := twoStores z s₁
  have src : q (a 8) = wire.reverse := (twoStores_right z s₁ 8).trans rfl
  have size : q (a 5) = marks n := (twoStores_right z s₁ 5).trans rfl
  obtain ⟨c,e,f⟩ := triangleSourceBounds s zero pos
  have le : ∀ r ∈ F, ∀ p ∈ r, p.1 ≤ M := by
    intro r hr p hp
    have lt : p.1 < n := f r hr p hp
    change 3*(n+F.length) ≤ M at c
    omega
  obtain ⟨v,hv,last⟩ := trianglesAfter_runs (a 8) (a 5) q n F M src size c e le
  let blank : Store 26 := fun _ => []
  have first := lift_first_run blank run
  have start : twoStores ((rawRowsBlock zero).machine.initial s.word).stack blank =
      ((triangleSourceBlock zero).machine.initial s.word).stack :=
    twoStores_initial (rawRowsBlock zero) (triangleSourceBlock zero) s.word
  rw [start] at first
  have grow := grow_on_bank run (a 8)
  change (q (a 8)).length ≤ (((rawRowsBlock zero).machine.initial s.word).stack (a 8)).length+u at grow
  rw [src,show ((rawRowsBlock zero).machine.initial s.word).stack (a 8) = [] from rfl,
    List.length_reverse,List.length_nil,Nat.zero_add] at grow
  refine ⟨u+v,?_,q,Block.seq_run first last,src,size⟩
  change u+v ≤ rawRowsBudget s.word.length zero +9*rawRowsBudget s.word.length zero+6*M+5+
    triangleEdgeBudget M
  change v ≤ 9*wire.length+6*M+5+triangleEdgeBudget M at hv
  omega

theorem triangleEdgeBudget_poly {M : Nat → Nat} (h : StepPolynomial M) :
    StepPolynomial (fun L => triangleEdgeBudget (M L)) := by
  let c := StepPolynomial.constant
  have a := ((c 24).mul h).add (c 6)
  have b := (((((c 366).mul h).add (c 249)).mul h).add (c 1))
  have d := ((c 3).mul h).add (c 1)
  have e := (((((c 216).mul h).add (c 259)).mul h).add (c 8))
  exact (((a.add b).add d).add e)

theorem triangleSourceBudget_poly (zero : Bool) : StepPolynomial (fun L => triangleSourceBudget L zero) := by
  let c := StepPolynomial.constant
  let M := ((c 15).mul ordinalPolynomial).add (c 3)
  let src := rawRowsBudget_poly zero
  exact ((((src.add ((c 9).mul src)).add ((c 6).mul M)).add (c 5)).add (triangleEdgeBudget_poly M))

#print axioms triangleSourceBlock_runs
#print axioms triangleSourceBudget_poly

end WidthPaper.ReductionComplete.Normalize



