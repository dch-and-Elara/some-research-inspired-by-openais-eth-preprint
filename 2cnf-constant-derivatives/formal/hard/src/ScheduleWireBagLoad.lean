import SchedulePullPlan
import SchedulePullBackward
import ScheduleWireBagWrite

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private abbrev controls := (firstBanks 44 12) ∘ (firstBanks 12 30)
private abbrev probe := (firstBanks 44 12) ∘ (nextBanks 12 30) ∘ (firstBanks 14 14)
private abbrev scan := probe ∘ firstBanks 12 0
private abbrev fuel := probe ∘ nextBanks 12 0
private abbrev output := nextBanks 44 12

private def bagPulls {d : Nat} (rowCount wireRank event bagLength vertices : Bank d) :
    List (BankPull d 58 (output 9)) :=
  [⟨event,controls 3,by decide⟩,⟨wireRank,controls 4,by decide⟩,⟨rowCount,controls 5,by decide⟩,
   ⟨wireRank,scan 4,by decide⟩,⟨event,fuel 0,by decide⟩,⟨bagLength,output 4,by decide⟩,
   ⟨vertices,output 8,by decide⟩]

def writeWireBagAfter {d : Nat} (rows rowCount wireRank event bagLength vertices : Bank d) : Block (d+60) :=
  (pullPlan (output 9) (bagPulls rowCount wireRank event bagLength vertices)).seq
    ((pullBackward rows (scan 0) (scan 2) (output 9)).seq
      (liftBlock (nextBanks d 58) writeWireBagBlock))

private def loaded (F : Emitter.RawCNF) (i t n : Nat) (out : Word) : Store 58 :=
  put (twoStores (wireBagInput F i t) (triangleBagFieldStore 0 n out)) (scan 0) []

/-- Route an existing reverse truth-row tape and the actual counters
into the bag membership scanner, then write one wire triangle if live. -/
theorem writeWireBagAfter_runs {d : Nat} (s : Store d)
    (rows rowCount wireRank event bagLength vertices : Bank d)
    (F : Emitter.RawCNF) (i t n M : Nat) (out : Word)
    (hw : s rows = (numericCNFWire F).reverse) (hf : s rowCount = marks F.length)
    (hi : s wireRank = marks i) (ht : s event = marks t)
    (hn : s bagLength = marks n) (ho : s vertices = out)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (needle : i ≤ M) :
    let b := wireBagTest F i t
    ∃ u ≤ 15*(numericCNFWire F).length+123*i+22*t+6*(F.length+n+out.length)+
        2*((72*M+328)*F.length+6)+133,
      (writeWireBagAfter rows rowCount wireRank event bagLength vertices).Run
        (twoStores s (fun _ : Bank 58 => [])) u
        (twoStores s (twoStores (wireBagResult F i t) (triangleBagFieldStore 0 (n+if b then 3 else 0)
          (if b then (vertexRecords [3*i,3*i+1,3*i+2]).reverse++out else out)))) := by
  dsimp only
  let q : Store 58 := fun _ => []
  let plan := bagPulls rowCount wireRank event bagLength vertices
  let p := loaded F i t n out
  let staged := twoStores (wireBagInput F i t) (triangleBagFieldStore 0 n out)
  have A := pullPlan_runs (output 9) plan s q rfl
  have insert : pulledStore plan s q = p := by
    simp only [plan,bagPulls,pulledStore,List.foldl_cons,List.foldl_nil,hf,hi,ht,hn,ho]
    funext j
    fin_cases j <;> first | rfl | exact List.append_nil _
  have clocks : pullPlanTime plan s = 12*t+12*i+6*(F.length+n+out.length)+15 := by
    simp only [plan,bagPulls,pullPlanTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      hf,hi,ht,hn,ho,marks_len]
    omega
  rw [insert,clocks] at A
  have B := pullBackward_runs rows (scan 0) (scan 2) (output 9) (by decide) (by decide) s p rfl rfl
  have ready : put p (scan 0) (numericCNFWire F) = staged := by
    change put (put staged (scan 0) []) (scan 0) (numericCNFWire F) = staged
    rw [put_again,← show staged (scan 0) = numericCNFWire F from rfl,put_same]
  simp only [hw,List.reverse_reverse,List.length_reverse,show p (scan 0) = [] from put_here ..,
    List.append_nil,ready] at B
  obtain ⟨u,hu,C⟩ := writeWireBagBlock_runs F i t M n out short bounded needle
  exact ⟨_,by omega,Block.seq_run A (Block.seq_run B (lift_next_run s C))⟩

#print axioms writeWireBagAfter_runs

end WidthPaper.ReductionComplete.Normalize
