import ScheduleWireBagInPlace
import ScheduleBagExact
import ScheduleEndpointWrite

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private def wireBagControl (F : Emitter.RawCNF) (left i t n : Nat) (out : Word) : Store 12 :=
  fun j => if j = 0 then marks left else if j = 3 then marks i else if j = 4 then marks t
    else if j = 5 then marks F.length else if j = 6 then (numericCNFWire F).reverse
    else if j = 7 then marks n else if j = 8 then out else []

private def route : WireBagRegisters 12 := ⟨6,5,3,4,7,8,9,by decide,by decide,by decide⟩
private abbrev l := firstBanks 12 58
private abbrev empty : Store 58 := fun _ => []

private def advance : Block 12 :=
  (changeOne 0 .pop).seq (changeOne 3 (.push true))

private def eligibleWireBagStep : Block 72 :=
  (writeWireBagInPlace route).seq (liftBlock l advance)

def eligibleWireBagLoop : Block 72 :=
  Block.loop (nonempty (l 0)) eligibleWireBagStep

def selectedWireVertices (F : Emitter.RawCNF) (t first remaining : Nat) : List Nat :=
  ((FinalTail.ids first remaining).filter (fun i => wireBagTest F i t)).flatMap
    (fun i => [3*i,3*i+1,3*i+2])

private theorem selectedWireVertices_next (F : Emitter.RawCNF) (t i k : Nat) :
    selectedWireVertices F t i (k+1) =
      (if wireBagTest F i t then [3*i,3*i+1,3*i+2] else []) ++ selectedWireVertices F t (i+1) k := by
  have h : FinalTail.ids i (k+1) = i::FinalTail.ids (i+1) k := by
    simp only [FinalTail.ids,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro j _
    change i+(j+1) = i+1+j
    omega
  unfold selectedWireVertices
  rw [h]
  cases h : wireBagTest F i t <;> simp [h]

private theorem advance_runs (F : Emitter.RawCNF) (k i t n : Nat) (out : Word) :
    advance.Run (wireBagControl F (k+1) i t n out) 4 (wireBagControl F k (i+1) t n out) := by
  let s := wireBagControl F (k+1) i t n out
  let q := wireBagControl F k i t n out
  have A := changeOne_run (0 : Bank 12) .pop s
  have f : put s 0 (StackOp.apply .pop (s 0)) = q := by funext j; fin_cases j <;> rfl
  rw [f] at A
  have B := changeOne_run (3 : Bank 12) (.push true) q
  have g : put q 3 (StackOp.apply (.push true) (q 3)) = wireBagControl F k (i+1) t n out := by
    funext j
    fin_cases j <;> rfl
  rw [g] at B
  exact Block.seq_run A B

def wireBagCycleBudget (M bytes rows event values : Nat) : Nat :=
  200*(15*bytes+123*M+22*event+6*(rows+values)+2*((72*M+328)*rows+6)+133)+6*values+80

private theorem eligibleWireBagStep_runs (F : Emitter.RawCNF) (k i t n M V : Nat) (out : Word)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (needle : i ≤ M) (len : n+out.length ≤ V) :
    let b := wireBagTest F i t
    ∃ u ≤ wireBagCycleBudget M (numericCNFWire F).length F.length t V-1,
      eligibleWireBagStep.Run (twoStores (wireBagControl F (k+1) i t n out) empty) u
        (twoStores (wireBagControl F k (i+1) t (n+(if b then 3 else 0))
          (if b then (vertexRecords [3*i,3*i+1,3*i+2]).reverse++out else out)) empty) := by
  dsimp only
  let b := wireBagTest F i t
  let c := n+(if b then 3 else 0)
  let w := if b then (vertexRecords [3*i,3*i+1,3*i+2]).reverse++out else out
  let s := wireBagControl F (k+1) i t n out
  obtain ⟨u,hu,A⟩ := writeWireBagInPlace_runs route s F i t n M out rfl rfl rfl rfl rfl rfl rfl
    short bounded needle
  have next : put (put s route.count (marks c)) route.vertices w = wireBagControl F (k+1) i t c w := by
    funext j
    fin_cases j <;> rfl
  rw [next] at A
  have A' : (writeWireBagInPlace route).Run (twoStores s empty) u
      (twoStores (wireBagControl F (k+1) i t c w) empty) := A
  have all := Block.seq_run A' (lift_first_run empty (advance_runs F k i t c w))
  refine ⟨u+4,?_,all⟩
  have fits : 15*(numericCNFWire F).length+123*i+22*t+6*(F.length+n+out.length)+
      2*((72*M+328)*F.length+6)+133 ≤
    15*(numericCNFWire F).length+123*M+22*t+6*(F.length+V)+2*((72*M+328)*F.length+6)+133 := by omega
  have scaled := Nat.mul_le_mul_left 200 fits
  unfold wireBagCycleBudget
  omega

private theorem tripleRecords_size (i M : Nat) (hi : i ≤ M) :
    (vertexRecords [3*i,3*i+1,3*i+2]).length+3 ≤ 18*M+15 := by
  simp only [vertexRecords,scalarStream,List.map_cons,List.map_nil,List.flatMap_cons,
    List.flatMap_nil,scalarRecord,ordinalField_marks,List.length_append,List.length_cons,List.length_nil,marks_len]
  omega

/-- Produce the wire portion of a fixed event bag from the physical
truth rows. The same scanner is reused for every wire in ascending order. -/
theorem eligibleWireBagLoop_runs (F : Emitter.RawCNF) (k i t n M V : Nat) (out : Word)
    (short : ∀ row ∈ F, row.length ≤ 3) (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M)
    (indices : i+k ≤ M) (len : n+out.length+(18*M+15)*k ≤ V) :
    ∃ u ≤ wireBagCycleBudget M (numericCNFWire F).length F.length t V*k+1,
      eligibleWireBagLoop.Run (twoStores (wireBagControl F k i t n out) empty) u
        (twoStores (wireBagControl F 0 (i+k) t (n+(selectedWireVertices F t i k).length)
          ((vertexRecords (selectedWireVertices F t i k)).reverse++out)) empty) := by
  induction k generalizing i n out with
  | zero =>
    have h : nonempty (l 0) (tops (twoStores (wireBagControl F 0 i t n out) empty)) = false := rfl
    exact ⟨1,by simp,by simpa [selectedWireVertices,FinalTail.ids,vertexRecords,scalarStream]
      using (Block.loop_done (B := eligibleWireBagStep) h)⟩
  | succ k ih =>
    let b := wireBagTest F i t
    let v := if b then [3*i,3*i+1,3*i+2] else []
    let next := (vertexRecords v).reverse++out
    let count := n+v.length
    have vlen : v.length+(vertexRecords v).length ≤ 18*M+15 := by
      cases h : b
      · simp [v,h,vertexRecords,scalarStream]
      · have a := tripleRecords_size i M (by omega)
        simp only [v,h,if_true,List.length_cons,List.length_nil]
        omega
    have nextLen : count+next.length+(18*M+15)*k ≤ V := by
      simp only [count,next,List.length_append,List.length_reverse]
      rw [Nat.mul_succ] at len
      omega
    obtain ⟨p,hp,A⟩ := eligibleWireBagStep_runs F k i t n M V out short bounded (by omega) (by omega)
    have A' : eligibleWireBagStep.Run (twoStores (wireBagControl F (k+1) i t n out) empty) p
        (twoStores (wireBagControl F k (i+1) t count next) empty) := by
      cases h : b <;>
        simpa [b,h,count,v,next,vertexRecords,scalarStream] using A
    obtain ⟨q,hq,B⟩ := ih (i+1) count next (by omega) nextLen
    have on : nonempty (l 0) (tops (twoStores (wireBagControl F (k+1) i t n out) empty)) = true := rfl
    have run := Block.loop_step on A' B
    have sum : i+1+k = i+(k+1) := by omega
    rw [sum] at run
    refine ⟨p+q+1,?_,?_⟩
    · rw [Nat.mul_succ]
      have positive : 0 < wireBagCycleBudget M (numericCNFWire F).length F.length t V := by
        unfold wireBagCycleBudget
        omega
      omega
    · rw [selectedWireVertices_next]
      simpa only [eligibleWireBagLoop,count,next,v,b,vertexRecords,scalarStream,List.map_append,List.flatMap_append,
        List.length_append,List.reverse_append,List.append_assoc,Nat.add_assoc] using run

#print axioms eligibleWireBagLoop_runs

end WidthPaper.ReductionComplete.Normalize
