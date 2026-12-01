import SchedulePositiveTriangleTable
import ScheduleAppendBagSections
import ReductionBags

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo CNFTrace CNFCompiler FinalTail Emitter

def positiveNumericBags (F : RawCNF) (w i n : Nat) (zero : Bool) : List (List Nat) :=
  let base := 3*(w+F.length)
  let pad := padCount (base-i)
  let a := base+pad
  let m := a-i
  let p := payloadSize zero n
  let start := a+p+m
  let len := 3+6*Nat.clog 2 m
  let second := start+len
  let p' := payloadSize zero (2*m+n)
  let finish := second+p'
  broadcast (ids start len++ids finish len)
    (numericTriangleBags w F++pathBags base pad++pathBags a p++
      (ids (a+p) m).map (fun j => [j])++pathBags second p')

private theorem pathBagStrict {a n : Nat} {b : List Nat} (h : b ∈ pathBags a n) :
    b.Pairwise (· < ·) := by
  unfold pathBags at h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact List.pairwise_singleton _ _
  · obtain ⟨⟨u,v⟩,hv,rfl⟩ := List.mem_map.mp h
    have h := (pathPairs_iff a n u v).mp hv
    simp [List.pairwise_cons]
    omega

theorem positiveNumericBags_eq (F : RawCNF) (w i n : Nat) (zero : Bool)
    (g : RawLayout) (base : g.n = 3*(w+F.length)) (inside : i ≤ w)
    (bags : g.bags.toList = numericTriangleBags w F) :
    (tailFields g i n zero).bags.toList = positiveNumericBags F w i n zero := by
  have earlier : 3*i ≤ g.n+padding g i := by rw [base]; omega
  unfold tailFields positiveNumericBags
  dsimp only
  rw [List.length_cons,bitRects_length,List.length_range,helperIds_length earlier,padding_eq,base,bags]
  simp only [show ∀ b : Nat, 3*(2*b+1) = 3+6*b from fun b => by omega]

abbrev positiveTriangleWork (zero : Bool) := triangleTableAfterWork (bagGuardWork zero)

def positiveSectionPlan (zero : Bool) : List (BagSection (positiveTriangleWork zero)) :=
  [⟨true,false,positiveTriangleBase zero,positiveTrianglePad zero⟩,
   ⟨true,false,positiveTriangleDim zero 0,positiveTriangleDim zero 4⟩,
   ⟨false,false,positiveTriangleDim zero 5,positiveTriangleDim zero 1⟩,
   ⟨true,true,positiveTriangleDim zero 10,positiveTriangleDim zero 9⟩]

def positiveBagsFinish (zero : Bool) : Block (bagSectionsWork (positiveTriangleWork zero)) :=
  let d := positiveTriangleWork zero
  @Block.seq (bagSectionsWork d)
    (@liftBlock (d+2) (bagSectionsWork d) (firstBanks (d+2) 104)
      (@pullBank d 0 (positiveTriangleTableBank zero) 0 1))
    (@appendBagSections d (positiveSectionPlan zero) (positiveTriangleDim zero 7)
        (positiveTriangleLeft zero) (positiveTriangleRight zero))

def positiveBagsBlock (zero : Bool) : Block (bagSectionsWork (positiveTriangleWork zero)) :=
  let d := positiveTriangleWork zero
  let k := bagSectionsWork d
  let mid : Block (d+2) := @liftBlock d (d+2) (firstBanks d 0) (positiveTriangleTableBlock zero)
  @Block.seq k (@liftBlock (d+2) k (firstBanks (d+2) 104) mid) (positiveBagsFinish zero)

def positiveBagsBudget (L : Nat) (zero : Bool) : Nat :=
  let T := positiveTriangleTableBudget L zero
  let M := L+T
  T+(6*M+2+(4*sectionTimeCap M+1))

theorem positiveBagsBudget_poly (zero : Bool) : StepPolynomial (fun L => positiveBagsBudget L zero) := by
  let T := positiveTriangleTableBudget_poly zero
  let M := StepPolynomial.identity.add T
  let c := StepPolynomial.constant
  exact T.add ((((c 6).mul M).add (c 2)).add (((c 4).mul (sectionTimeCap_poly M)).add (c 1)))

def positiveBagsBank (zero : Bool) : Bank (bagSectionsWork (positiveTriangleWork zero)) :=
  firstBanks (positiveTriangleWork zero+2) 104 (nextBanks (positiveTriangleWork zero) 0 0)

private theorem positiveBagConcatenation (F : RawCNF) (w i n : Nat) (zero : Bool) :
    let base := 3*(w+F.length)
    let pad := padCount (base-i)
    let a := base+pad
    let m := a-i
    let p := payloadSize zero n
    let start := a+p+m
    let len := 3+6*Nat.clog 2 m
    let second := start+len
    let p' := payloadSize zero (2*m+n)
    let finish := second+p'
    let l := ids start len
    let r := ids finish len
    positiveNumericBags F w i n zero =
      broadcast (l++r) (numericTriangleBags w F)++
        bandRows false l r (pathBags base pad)++bandRows false l r (pathBags a p)++
        bandRows false l r ((ids (a+p) m).map fun j => [j])++bandRows true l r (pathBags second p') := by
  dsimp only
  let base := 3*(w+F.length)
  let pad := padCount (base-i)
  let a := base+pad
  let m := a-i
  let p := payloadSize zero n
  let start := a+p+m
  let len := 3+6*Nat.clog 2 m
  let second := start+len
  let p' := payloadSize zero (2*m+n)
  let finish := second+p'
  let l := ids start len
  let r := ids finish len
  have levels : start+len ≤ finish := Nat.le_add_right .. 
  have bound {a' n' : Nat} (h : a'+n' ≤ start) (b : List Nat) (hb : b ∈ pathBags a' n') :
      ∀ v ∈ b, v < start := fun v hv => ((mem_ids ..).mp ((pathBag_members hb).2 v hv)).2.trans_le h
  have pad' := bandRows_exact false (pathBags base pad) start len finish
    (fun _ h => pathBagStrict h) levels (bound (by dsimp only [start,a]; omega))
  have payload := bandRows_exact false (pathBags a p) start len finish
    (fun _ h => pathBagStrict h) levels (bound (by dsimp only [start]; omega))
  have markers := bandRows_exact false ((ids (a+p) m).map fun j => [j]) start len finish
    (by intro b h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact List.pairwise_singleton _ _) levels
    (by
      intro b hb v hv
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      have eq := List.mem_singleton.mp hv
      subst v
      exact ((mem_ids ..).mp hj).2)
  have payload' := bandRows_exact true (pathBags second p') start len finish
    (fun _ h => pathBagStrict h) levels (by
      intro b hb v hv
      exact (mem_ids ..).mp ((pathBag_members hb).2 v hv))
  change broadcast (l++r) (numericTriangleBags w F++pathBags base pad++pathBags a p++
      (ids (a+p) m).map (fun j => [j])++pathBags second p') = _
  rw [pad',payload,markers,payload']
  simp only [broadcast,List.map_append]
  rfl

#print axioms positiveNumericBags_eq
#print axioms positiveBagsBudget_poly
#print axioms positiveBagConcatenation

open private WidthPaper.ReductionComplete.Normalize.sectionAcc from ScheduleAppendBagSections

def positiveBagInput (zero : Bool) (j : Bank (positiveTriangleWork zero)) :
    Bank (bagSectionsWork (positiveTriangleWork zero)) :=
  firstBanks (positiveTriangleWork zero+2) 104 (firstBanks (positiveTriangleWork zero) 0 j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
theorem positiveBagsBlock_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
    let p := CanonicalTrace.source s
    let net := Emitter.scheduledNet p zero (Nat.zero_lt_of_lt live.2)
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    let base := 3*(w+F.length)
    let pad := padCount (base-net.inputs)
    let a := base+pad
    let m := a-net.inputs
    let width := Nat.clog 2 m
    ∃ t ≤ positiveBagsBudget s.word.length zero, ∃ q : Store (bagSectionsWork (positiveTriangleWork zero)),
      (positiveBagsBlock zero).Run ((positiveBagsBlock zero).machine.initial s.word).stack t q ∧
      q (positiveBagsBank zero) = (bagTable (positiveNumericBags F w net.inputs p.n zero)).reverse ∧
      (∀ j : Bank 18, q (positiveBagInput zero (positiveTriangleDim zero j)) =
        crownOffsetResult a m p.n width zero j) ∧
      q (positiveBagInput zero (positiveTrianglePad zero)) = marks pad ∧
      q (positiveBagInput zero (positiveTriangleEvents zero)) = marks (F.length+w) := by
  dsimp only
  let d := positiveTriangleWork zero
  let p := CanonicalTrace.source s
  let net := Emitter.scheduledNet p zero (Nat.zero_lt_of_lt live.2)
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let base := 3*(w+F.length)
  let i := net.inputs
  let pad := padCount (base-i)
  let a := base+pad
  let m := a-i
  let width := Nat.clog 2 m
  let len := 3+6*width
  let pay := payloadSize zero p.n
  let start := a+pay+m
  let second := start+len
  let pay' := payloadSize zero (2*m+p.n)
  let finish := second+pay'
  let l := ids start len
  let r := ids finish len
  let prev := (bagTable (broadcast (l++r) (numericTriangleBags w F))).reverse
  let T := positiveTriangleTableBudget s.word.length zero
  let M := s.word.length+T
  let B := positiveTriangleTableBlock zero
  obtain ⟨u,hu,z,A,table,dims,bases,pads,L,R,events⟩ := positiveTriangleTableBlock_runs s zero live
  change B.Run (B.machine.initial s.word).stack u z at A
  have cap (j : Bank d) : (z j).length ≤ M := by
    refine (grow_on_bank A j).trans (Nat.add_le_add ?_ hu)
    change (if j.val = 0 then s.word else []).length ≤ s.word.length
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have a0 : z (positiveTriangleDim zero 0) = marks a := (dims 0).trans rfl
  have a1 : z (positiveTriangleDim zero 1) = marks m := (dims 1).trans rfl
  have a4 : z (positiveTriangleDim zero 4) = marks pay := (dims 4).trans rfl
  have a5 : z (positiveTriangleDim zero 5) = marks (a+pay) := (dims 5).trans rfl
  have a7 : z (positiveTriangleDim zero 7) = marks len := (dims 7).trans rfl
  have a9 : z (positiveTriangleDim zero 9) = marks pay' := (dims 9).trans rfl
  have a10 : z (positiveTriangleDim zero 10) = marks second := (dims 10).trans rfl
  have a12 : z (positiveTriangleDim zero 12) = marks (finish+len) := (dims 12).trans rfl
  have N := cap (positiveTriangleDim zero 12)
  rw [a12,marks_len] at N
  have lg : z (positiveTriangleDim zero 7) = marks l.length := by rw [a7,ids_length]
  have left := cap (positiveTriangleLeft zero)
  have right := cap (positiveTriangleRight zero)
  rw [L,List.length_reverse] at left
  rw [R,List.length_reverse] at right
  have lcap : l.length ≤ M := by rw [ids_length]; omega
  have baseRead : z (positiveTriangleBase zero) = marks base := bases
  have padRead : z (positiveTrianglePad zero) = marks pad := pads
  have haveFit (sec : BagSection d) (lo hi : Nat)
      (v : z sec.start = marks lo) (w : z sec.count = marks hi) (h : lo+hi ≤ M) : bagSectionFits z sec M := by
    simpa only [bagSectionFits,v,w,marks_len,true_and] using h
  have bounds : ∀ sec ∈ positiveSectionPlan zero, bagSectionFits z sec M := by
    intro sec hs
    simp only [positiveSectionPlan,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · exact haveFit _ base pad baseRead padRead (by dsimp only [finish,second,start,a] at N; omega)
    · exact haveFit _ a pay a0 a4 (by dsimp only [finish,second,start] at N; omega)
    · exact haveFit _ (a+pay) m a5 a1 (by dsimp only [finish,second,start] at N; omega)
    · exact haveFit _ second pay' a10 a9 (by dsimp only [finish] at N; omega)
  obtain ⟨v,hv,D⟩ := @appendBagSections_runs d z (positiveSectionPlan zero) (positiveTriangleDim zero 7)
    (positiveTriangleLeft zero) (positiveTriangleRight zero) M l r prev lg L R (by simp [l,r]) bounds lcap left right
  have eq :
      (positiveSectionPlan zero).flatMap (fun sc => bagSectionRows z sc l r) =
        bandRows false l r (pathBags base pad)++bandRows false l r (pathBags a pay)++
          bandRows false l r ((ids (a+pay) m).map fun j => [j])++bandRows true l r (pathBags second pay') := by
    simp [positiveSectionPlan,bagSectionRows,baseRead,padRead,a0,a1,a4,a5,a9,a10,marks_len,List.append_assoc]
  have exactBags := positiveBagConcatenation F w i p.n zero
  change positiveNumericBags F w i p.n zero = broadcast (l++r) (numericTriangleBags w F)++
    bandRows false l r (pathBags base pad)++bandRows false l r (pathBags a pay)++
    bandRows false l r ((ids (a+pay) m).map fun j => [j])++bandRows true l r (pathBags second pay') at exactBags
  have output :
      (bagTable ((positiveSectionPlan zero).flatMap fun sc => bagSectionRows z sc l r)).reverse++prev =
        (bagTable (positiveNumericBags F w i p.n zero)).reverse := by
    rw [eq,exactBags]
    simp only [prev,bagTable,List.flatMap_append,List.reverse_append,List.append_assoc]
  rw [output] at D
  let blank0 : Store 0 := fun _ => []
  let blank104 : Store 104 := fun _ => []
  let acc := WidthPaper.ReductionComplete.Normalize.sectionAcc prev
  have copy := pullBank_runs (positiveTriangleTableBank zero) (0 : Bank 0) 1 (by decide) z blank0 rfl
  have dest : put blank0 0 prev = acc := by
    funext j
    fin_cases j <;> rfl
  have h : z (positiveTriangleTableBank zero) = prev := table
  have seed : (@pullBank d 0 (positiveTriangleTableBank zero) 0 1).Run (@twoStores d 0 z blank0)
      (6*prev.length+2) (@twoStores d 0 z acc) := by
    simpa only [h,show blank0 0 = [] from rfl,List.append_nil,dest] using copy
  have prevCap := cap (positiveTriangleTableBank zero)
  rw [h] at prevCap
  let mid : Block (d+2) := @liftBlock d (d+2) (firstBanks d 0) B
  have P := @lift_first_run d 0 B _ z u blank0 A
  rw [@twoStores_initial d 0 B mid s.word] at P
  have P' := @lift_first_run (d+2) 104 mid _ _ u blank104 P
  rw [@twoStores_initial (d+2) 104 mid (positiveBagsBlock zero) s.word] at P'
  have D' : (positiveBagsFinish zero).Run (@twoStores (d+2) 104 (@twoStores d 0 z blank0) blank104)
      (6*prev.length+2+v) _ := Block.seq_run (@lift_first_run (d+2) 104 _ _ _ _ blank104 seed) D
  have total : u+(6*prev.length+2+v) ≤ positiveBagsBudget s.word.length zero := by
    change u ≤ T at hu
    change v ≤ sectionTimeCap M*4+1 at hv
    change u+(6*prev.length+2+v) ≤ T+(6*M+2+(4*sectionTimeCap M+1))
    rw [Nat.mul_comm 4]
    omega
  refine ⟨_,total,_,Block.seq_run P' D',?_,?_,?_,?_⟩
  · unfold positiveBagsBank
    rw [twoStores_left,twoStores_right]
    rfl
  · intro j
    unfold positiveBagInput
    rw [twoStores_left,twoStores_left,dims]
  · unfold positiveBagInput
    rw [twoStores_left,twoStores_left,pads]
  · unfold positiveBagInput
    rw [twoStores_left,twoStores_left,events]

#print axioms positiveBagsBlock_runs

end WidthPaper.ReductionComplete.Normalize

