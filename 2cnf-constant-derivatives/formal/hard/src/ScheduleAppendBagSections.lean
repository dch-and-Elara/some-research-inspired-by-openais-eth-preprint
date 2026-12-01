import ScheduleRegularSectionLoad
import AddressPolyBound

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

structure BagSection (d : Nat) where
  path : Bool
  middle : Bool
  start : Bank d
  count : Bank d

def bagSectionRows {d : Nat} (s : Store d) (sec : BagSection d) (l r : List Nat) : List (List Nat) :=
  let a := (s sec.start).length
  let n := (s sec.count).length
  bandRows sec.middle l r (if sec.path then pathBags a n else (ids a n).map fun j => [j])

def bagSectionFits {d : Nat} (s : Store d) (sec : BagSection d) (M : Nat) : Prop :=
  s sec.start = marks (s sec.start).length ∧ s sec.count = marks (s sec.count).length ∧
    (s sec.start).length+(s sec.count).length ≤ M

private def sectionAcc (out : Word) : Store 0 := fun j => if j = 0 then out else []

abbrev bagSectionsWork (d : Nat) := d+2+106

private def captureRegularSection {d : Nat} : Block (bagSectionsWork d) :=
  copyForward (nextBanks (d+2) 104 regularResultBank)
    (firstBanks (d+2) 104 (nextBanks d 0 0)) (nextBanks (d+2) 104 (regularCountGroup 1))

private def appendBagSection {d : Nat} (sec : BagSection d) (len lhs rhs : Bank d) : Block (bagSectionsWork d) :=
  let p := firstBanks d 0
  (regularSectionAfter sec.path sec.middle (p sec.start) (p sec.count) (p len) (p lhs) (p rhs)).seq
    (captureRegularSection.seq (liftBlock (nextBanks (d+2) 104) blankBanks))

def appendBagSections {d : Nat} (ss : List (BagSection d)) (len lhs rhs : Bank d) : Block (bagSectionsWork d) :=
  ss.foldr (fun sec tail => (appendBagSection sec len lhs rhs).seq tail) Block.skip

def sectionTimeCap (M : Nat) : Nat := 400*((128*M+235)*M+30*M+13)+120

theorem sectionTimeCap_poly {p : Nat → Nat} (h : StepPolynomial p) :
    StepPolynomial (fun L => sectionTimeCap (p L)) := by
  let c := StepPolynomial.constant
  exact ((c 400).mul ((((((c 128).mul h).add (c 235)).mul h).add ((c 30).mul h)).add (c 13))).add (c 120)

theorem appendBagSection_runs {d : Nat} (s : Store d) (sec : BagSection d) (len lhs rhs : Bank d)
    (M : Nat) (l r : List Nat) (out : Word)
    (guards : s len = marks l.length) (lhsRead : s lhs = (vertexRecords l).reverse)
    (rhsRead : s rhs = (vertexRecords r).reverse) (same : l.length = r.length)
    (fit : bagSectionFits s sec M) (guardCap : l.length ≤ M)
    (leftCap : (vertexRecords l).length ≤ M) (rightCap : (vertexRecords r).length ≤ M) :
    ∃ t ≤ sectionTimeCap M,
      (appendBagSection sec len lhs rhs).Run
        (@twoStores (d+2) 104 (@twoStores d 0 s (sectionAcc out)) (fun _ => [])) t
        (@twoStores (d+2) 104 (@twoStores d 0 s (sectionAcc
          ((bagTable (bagSectionRows s sec l r)).reverse++out))) (fun _ => [])) := by
  let a := (s sec.start).length
  let n := (s sec.count).length
  let count := sectionAcc out
  let p := firstBanks d 0
  let q := twoStores s count
  let blank : Store 104 := fun _ => []
  let last := if sec.path then a+(n-1) else a+n
  let tape := (bagTable (bagSectionRows s sec l r)).reverse
  let state := twoStores (regularBagFrame last l r tape) (regularFuelStore 0)
  obtain ⟨u,hu,A⟩ := regularSectionAfter_runs sec.path sec.middle q (p sec.start) (p sec.count) (p len) (p lhs) (p rhs)
    a n M l r ((twoStores_left ..).trans fit.1) ((twoStores_left ..).trans fit.2.1)
    ((twoStores_left ..).trans guards) ((twoStores_left ..).trans lhsRead) ((twoStores_left ..).trans rhsRead)
    fit.2.2 same
  have step := fit.2.2
  change a+n ≤ M at step
  have cost : regularRowBudget M l r ≤ 128*M+235 := by unfold regularRowBudget; omega
  have ncap := Nat.mul_le_mul cost (show n ≤ M by omega)
  have tc : u ≤ (128*M+235)*M+30*M+13 := by omega
  have A' : (regularSectionAfter sec.path sec.middle (p sec.start) (p sec.count) (p len) (p lhs) (p rhs)).Run
      (@twoStores (d+2) 104 q blank) u (@twoStores (d+2) 104 q state) := A
  have cap (j : Bank 104) : (state j).length ≤ u := by
    have h := grow_on_bank A' (nextBanks (d+2) 104 j)
    simpa only [twoStores_right,show blank j = [] from rfl,List.length_nil,Nat.zero_add] using h
  have read : state regularResultBank = tape := (twoStores_left ..).trans ((twoStores_right ..).trans rfl)
  have wc := cap regularResultBank
  rw [read] at wc
  let source := nextBanks (d+2) 104 regularResultBank
  let dst := firstBanks (d+2) 104 (nextBanks d 0 0)
  let scratch := nextBanks (d+2) 104 (regularCountGroup 1)
  have B := copyForward_runs source dst scratch (bank_groups_disjoint _ _).symm
    (fun he => (show regularResultBank ≠ regularCountGroup 1 by decide) ((nextBanks (d+2) 104).injective he))
    (bank_groups_disjoint _ _) (@twoStores (d+2) 104 q state)
    ((twoStores_right ..).trans ((twoStores_right ..).trans rfl))
  have f : put count 0 (tape++out) = sectionAcc (tape++out) := by
    funext j
    fin_cases j <;> rfl
  let q' := twoStores s (sectionAcc (tape++out))
  have B' : (captureRegularSection : Block (bagSectionsWork d)).Run (@twoStores (d+2) 104 q state)
      (6*tape.length+2) (@twoStores (d+2) 104 q' state) := by
    simpa only [source,dst,scratch,q,q',twoStores_left,twoStores_right,twoStores_put_first,twoStores_put_next,
      read,show count 0 = out from rfl,f] using B
  obtain ⟨v,hv,C⟩ := blankBanks_runs state u cap
  refine ⟨u+(6*tape.length+2+v),?_,Block.seq_run A' (Block.seq_run B' (lift_next_run q' C))⟩
  unfold sectionTimeCap
  omega

theorem appendBagSections_runs {d : Nat} (s : Store d) (ss : List (BagSection d)) (len lhs rhs : Bank d)
    (M : Nat) (l r : List Nat) (out : Word)
    (guards : s len = marks l.length) (lhsRead : s lhs = (vertexRecords l).reverse)
    (rhsRead : s rhs = (vertexRecords r).reverse) (same : l.length = r.length)
    (fit : ∀ sec ∈ ss, bagSectionFits s sec M) (guardCap : l.length ≤ M)
    (leftCap : (vertexRecords l).length ≤ M) (rightCap : (vertexRecords r).length ≤ M) :
    ∃ t ≤ sectionTimeCap M*ss.length+1,
      (appendBagSections ss len lhs rhs).Run
        (@twoStores (d+2) 104 (@twoStores d 0 s (sectionAcc out)) (fun _ => [])) t
        (@twoStores (d+2) 104 (@twoStores d 0 s (sectionAcc
          ((bagTable (ss.flatMap fun sec => bagSectionRows s sec l r)).reverse++out))) (fun _ => [])) := by
  induction ss generalizing out with
  | nil => exact ⟨1,le_rfl,Block.skip_run _⟩
  | cons sec ss ih =>
    obtain ⟨u,hu,A⟩ := appendBagSection_runs s sec len lhs rhs M l r out guards lhsRead rhsRead same
      (fit _ List.mem_cons_self) guardCap leftCap rightCap
    obtain ⟨v,hv,B⟩ := ih ((bagTable (bagSectionRows s sec l r)).reverse++out)
      (fun a ha => fit a (List.mem_cons_of_mem _ ha))
    refine ⟨u+v,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · simpa only [appendBagSections,List.foldr_cons,List.flatMap_cons,bagTable,List.flatMap_append,
        List.reverse_append,List.append_assoc] using Block.seq_run A B

#print axioms sectionTimeCap_poly
#print axioms appendBagSections_runs

end WidthPaper.ReductionComplete.Normalize

