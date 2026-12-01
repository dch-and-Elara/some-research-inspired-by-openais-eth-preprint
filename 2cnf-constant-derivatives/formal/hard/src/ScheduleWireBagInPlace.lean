import ScheduleWireBagLoad

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

structure WireBagRegisters (d : Nat) where
  rows : Bank d
  rowCount : Bank d
  rank : Bank d
  event : Bank d
  count : Bank d
  vertices : Bank d
  scratch : Bank d
  verticesCount : vertices ≠ count
  countScratch : count ≠ scratch
  verticesScratch : vertices ≠ scratch

private def kept (d : Nat) := firstBanks d 58
private def work (d : Nat) := nextBanks d 58
private def field (d : Nat) (j : Bank 12) := work d (nextBanks 44 12 j)

private def saveWireBag {d : Nat} (b : WireBagRegisters d) : Block (d+60) :=
  (assignBank (field d 4) (kept d b.count) (kept d b.scratch)).seq
    ((assignBank (field d 8) (kept d b.vertices) (kept d b.scratch)).seq
      (liftBlock (work d) blankBanks))

def writeWireBagInPlace {d : Nat} (b : WireBagRegisters d) : Block (d+60) :=
  (writeWireBagAfter b.rows b.rowCount b.rank b.event b.count b.vertices).seq (saveWireBag b)

private theorem saveField {d : Nat} (s : Store d) (p : Store 58) (src : Bank 12)
    (dest tmp : Bank d) (apart : dest ≠ tmp) (empty : s tmp = []) :
    (assignBank (field d src) (kept d dest) (kept d tmp)).Run (twoStores s p)
      (3*(s dest).length+1+(6*(p (nextBanks 44 12 src)).length+2))
      (twoStores (put s dest (p (nextBanks 44 12 src))) p) := by
  have r := assignBank_runs (field d src) (kept d dest) (kept d tmp)
    (bank_groups_disjoint _ _).symm (bank_groups_disjoint _ _).symm
    (fun eq => apart ((kept d).injective eq)) (twoStores s p) ((twoStores_left _ _ _).trans empty)
  simpa only [field,work,kept,twoStores_left,twoStores_right,twoStores_put_first] using r

/-- Update the resident bag and restore the work group for the next rank.
The bound includes discarding the previous fields and clearing the copy
of the truth-row tape. -/
theorem writeWireBagInPlace_runs {d : Nat} (b : WireBagRegisters d) (s : Store d)
    (F : Emitter.RawCNF) (i t n M : Nat) (out : Word)
    (hw : s b.rows = (numericCNFWire F).reverse) (hf : s b.rowCount = marks F.length)
    (hi : s b.rank = marks i) (ht : s b.event = marks t)
    (hn : s b.count = marks n) (ho : s b.vertices = out) (empty : s b.scratch = [])
    (short : ∀ row ∈ F, row.length ≤ 3)
    (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (needle : i ≤ M) :
    let selected := wireBagTest F i t
    let nextCount := n+(if selected then 3 else 0)
    let nextVertices := if selected then (vertexRecords [3*i,3*i+1,3*i+2]).reverse++out else out
    let T := 15*(numericCNFWire F).length+123*i+22*t+6*(F.length+n+out.length)+
        2*((72*M+328)*F.length+6)+133
    ∃ u ≤ 200*T+6*(n+out.length)+75,
      (writeWireBagInPlace b).Run (twoStores s (fun _ : Bank 58 => [])) u
        (twoStores (put (put s b.count (marks nextCount)) b.vertices nextVertices) (fun _ => [])) := by
  dsimp only
  let selected := wireBagTest F i t
  let count := n+(if selected then 3 else 0)
  let vertices := if selected then (vertexRecords [3*i,3*i+1,3*i+2]).reverse++out else out
  obtain ⟨u,hu,A⟩ := writeWireBagAfter_runs s b.rows b.rowCount b.rank b.event b.count b.vertices F i t n M
    out hw hf hi ht hn ho short bounded needle
  let p := twoStores (wireBagResult F i t) (triangleBagFieldStore 0 count vertices)
  let q := put s b.count (marks count)
  let r := put q b.vertices vertices
  have w (j : Bank 58) : (p j).length ≤ u := by
    have g := grow_on_bank A (nextBanks d 58 j)
    change (twoStores s p (nextBanks d 58 j)).length ≤
      (twoStores s (fun _ : Bank 58 => []) (nextBanks d 58 j)).length+u at g
    simpa only [twoStores_right,List.length_nil,Nat.zero_add] using g
  have f (k : Bank 12) : p (nextBanks 44 12 k) = triangleBagFieldStore 0 count vertices k :=
    twoStores_right _ _ _
  have x : p (nextBanks 44 12 4) = marks count := (f 4).trans rfl
  have y : p (nextBanks 44 12 8) = vertices := (f 8).trans rfl
  have B := saveField s p 4 b.count b.scratch b.countScratch empty
  rw [x,hn,marks_len,marks_len] at B
  have bq : q b.scratch = [] := (put_other _ b.countScratch.symm _).trans empty
  have C := saveField q p 8 b.vertices b.scratch b.verticesScratch bq
  have growCount := w (nextBanks 44 12 4)
  have growVertices := w (nextBanks 44 12 8)
  rw [x,marks_len] at growCount
  rw [y] at growVertices
  have previous : q b.vertices = out := (put_other _ b.verticesCount _).trans ho
  rw [y,previous] at C
  obtain ⟨v,hv,D⟩ := blankBanks_runs p u w
  have up := lift_next_run r D
  have run := Block.seq_run A (Block.seq_run B (Block.seq_run C up))
  exact ⟨_,by simp only [Nat.add_mul] at hv; omega,run⟩

#print axioms writeWireBagInPlace_runs

end WidthPaper.ReductionComplete.Normalize
