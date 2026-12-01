import AddressXorRows
import AddressMembershipSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire CNFCompiler

private abbrev g := firstBanks 12 12
private abbrev a := nextBanks 12 12

private def beginExcludes : Block 26 :=
  (liftBlock g emitAddressEquality).seq
    ((assignBank (g 6) (a 4) (a 7)).seq (clear (g 6)))

private theorem beginExcludes_runs (bits mask out : Word) (pin fresh : Nat) :
    ∃ t ≤ 24*fresh+29,
      beginExcludes.Run (xorRowsStore bits mask out pin fresh 0) t
        (xorRowsStore bits mask ((numberedGateWord (.const true)).reverse++out) pin (fresh+1) fresh) := by
  let first := addressGateState [] out 0 fresh 0
  let right := exclusionStore bits mask pin 0
  let seed := (numberedGateWord (.const true)).reverse++out
  let done := addressGateState [] seed 0 (fresh+1) fresh
  obtain ⟨u,hu,run⟩ := emitAddressEquality_runs [] out 0 fresh 0 (fresh+1) (by simp) (by simp)
  have pre : emitAddressEquality.Run first u done := by
    simpa only [first,done,seed,addressEqualityOutput,addressWalkOutput,List.length_nil,Nat.add_zero,
      gateStream,List.flatMap_cons,List.flatMap_nil,List.append_nil] using run
  have copy := assignBank_runs (g 6) (a 4) (a 7) (bank_groups_disjoint _ _)
    (bank_groups_disjoint _ _) (by decide) (twoStores done right) rfl
  simp only [twoStores_right,twoStores_left,twoStores_put_next,
    show done 6 = marks fresh from rfl,show right 4 = [] from rfl,marks_len,List.length_nil] at copy
  have target : put right 4 (marks fresh) = exclusionStore bits mask pin fresh := by
    funext i
    fin_cases i <;> rfl
  rw [target] at copy
  have erase := clear_run (g 6) (twoStores done (exclusionStore bits mask pin fresh))
  simp only [twoStores_left,twoStores_put_first,show done 6 = marks fresh from rfl,marks_len] at erase
  have next : put done 6 [] = addressGateState [] seed 0 (fresh+1) 0 := by
    funext i
    fin_cases i <;> rfl
  rw [next] at erase
  have all := Block.seq_run (lift_first_run right pre) (Block.seq_run copy erase)
  simp only [List.length_nil,Nat.mul_zero,Nat.zero_add] at hu
  exact ⟨_,by omega,all⟩

def excludesAfterMask : Block 26 := beginExcludes.seq emitAddressXors

def excludesGateOutput (bits mask : Word) (pin fresh : Nat) : List (Gate Nat) × Nat × Nat :=
  let suffix := xorRowsEmit bits mask pin (fresh+1) fresh
  (.const true::suffix.1,suffix.2.1,suffix.2.2)

theorem excludesAfterMask_runs (bits mask out : Word) (pin fresh U : Nat)
    (p : pin+bits.length ≤ U) (f : fresh+1+(2*bits.length+2)*mask.length ≤ U) :
    let result := excludesGateOutput bits mask pin fresh
    ∃ t ≤ 24*fresh+29+(((100*(U+1)+7)*bits.length+500*(U+1)+13)*mask.length+1),
      excludesAfterMask.Run (xorRowsStore bits mask out pin fresh 0) t
        (xorRowsStore ((List.range mask.length).foldl (fun q _ => bumpAddressBits q) bits) []
          ((gateStream result.1).reverse++out) pin result.2.1 result.2.2) := by
  obtain ⟨u,hu,seed⟩ := beginExcludes_runs bits mask out pin fresh
  obtain ⟨v,hv,walk⟩ := emitAddressXors_runs bits mask ((numberedGateWord (.const true)).reverse++out)
    pin (fresh+1) fresh U p f (by omega)
  refine ⟨u+v,by omega,?_⟩
  simpa only [excludesGateOutput,gateStream,List.flatMap_cons,List.reverse_append,List.append_assoc]
    using Block.seq_run seed walk

private abbrev membershipBanks := firstBanks 12 26
private abbrev emitterBanks := nextBanks 12 26
private abbrev maskBank : Bank 26 := a 1

/-- Generate the membership mask by scanning the actual address table
and feed it to the numbered-gate emitter in the same physical machine. -/
def emitExcludesFromRows : Block 40 :=
  (liftBlock membershipBanks addressMembershipScan).seq
    ((move (membershipBanks 9) (emitterBanks maskBank)).seq (liftBlock emitterBanks excludesAfterMask))

theorem emitExcludesFromRows_runs (s : SAT3) (nonempty : 0 < (emitterRows s).length)
    (target : RankedLiteral) (bits wire : Word) (pin fresh U : Nat)
    (p : pin+bits.length ≤ U) (f : fresh+1+(2*bits.length+2)*(paddedRankedSourceRows s).length ≤ U) :
    let cs := paddedRankedSourceRows s
    let mask := cs.map (fun row => decide (target ∈ row))
    let result := excludesGateOutput bits mask pin fresh
    let C := paddedAddressCost s.word.length
    ∃ t ≤ (74*C+16)*C+1+(3*mask.length+1)+(24*fresh+29+
      (((100*(U+1)+7)*bits.length+500*(U+1)+13)*mask.length+1)),
      emitExcludesFromRows.Run
        (twoStores (hitStreamState (paddedAddressWord s) [] target) (xorRowsStore bits [] wire pin fresh 0)) t
        (twoStores (hitStreamState [] [] target)
          (xorRowsStore ((List.range mask.length).foldl (fun q _ => bumpAddressBits q) bits) []
            ((gateStream result.1).reverse++wire) pin result.2.1 result.2.2)) := by
  dsimp only
  let mask := (paddedRankedSourceRows s).map (fun row => decide (target ∈ row))
  let left := hitStreamState [] mask.reverse target
  let right := xorRowsStore bits [] wire pin fresh 0
  obtain ⟨u,hu,scanned⟩ := paddedMembershipScan_runs s nonempty [] target
  rw [List.append_nil] at scanned
  have scan := lift_first_run right scanned
  have shuttle := move_run (membershipBanks 9) (emitterBanks maskBank)
    (bank_groups_disjoint _ _).symm (twoStores left right)
  have o : left 9 = mask.reverse := rfl
  have emptyMask : right maskBank = [] := rfl
  simp only [twoStores_left,twoStores_right,twoStores_put_first,twoStores_put_next,
    o,emptyMask,List.length_reverse,List.reverse_reverse,List.append_nil] at shuttle
  have l : put left 9 [] = hitStreamState [] [] target := by
    funext i
    fin_cases i <;> rfl
  have r : put right maskBank mask = xorRowsStore bits mask wire pin fresh 0 := by
    change put (twoStores (addressGateState [] wire 0 fresh 0) (exclusionStore bits [] pin 0))
      (nextBanks 12 12 1) mask = _
    rw [twoStores_put_next]
    apply congrArg (twoStores (addressGateState [] wire 0 fresh 0))
    funext i
    fin_cases i <;> rfl
  rw [l,r] at shuttle
  have f' : fresh+1+(2*bits.length+2)*mask.length ≤ U := by simpa only [mask,List.length_map] using f
  obtain ⟨v,hv,walk⟩ := excludesAfterMask_runs bits mask wire pin fresh U p f'
  have run := Block.seq_run scan (Block.seq_run shuttle (lift_next_run (hitStreamState [] [] target) walk))
  refine ⟨u+(3*mask.length+1+v),?_,run⟩
  change _ ≤ _+ (3*mask.length+1) + (24*fresh+29+
    (((100*(U+1)+7)*bits.length+500*(U+1)+13)*mask.length+1))
  omega

#print axioms excludesAfterMask_runs
#print axioms emitExcludesFromRows_runs

end WidthPaper.ReductionComplete.Normalize

