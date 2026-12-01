import SchedulePayload
import TailPrimitives

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire FinalTail

private def endpointWire (xs : List Nat) : Word := xs.flatMap ordinalField

def anchorStore (unread : Word) (anchor : Nat) (out : Word) : Store 12 :=
  fun j => if j = 0 then unread else if j = 4 then marks anchor else if j = 8 then out else []

private def anchoredRow : TruthRows := [[(0,true),(1,true)]]
private def emitAnchoredEdge : Block 12 :=
  (readTagAt 0 2 3 (by decide) (by decide) (by decide)).seq
    ((writeTruthRows anchoredRow).seq (clear 3))

private theorem emitAnchoredEdge_runs (v anchor M : Nat) (tail out : Word)
    (hv : v ≤ M) (ha : anchor ≤ M) :
    ∃ t ≤ 29*M+30,
      emitAnchoredEdge.Run (anchorStore (ordinalField v++tail) anchor out) t
        (anchorStore tail anchor ((numericRowWire (positiveRow v anchor)).reverse++out)) := by
  let s := anchorStore (ordinalField v++tail) anchor out
  let reg := (![v,anchor,0] : Fin 3 → Nat)
  let q := put (anchorStore tail anchor out) 3 (marks v)
  let new := (numericRowWire (positiveRow v anchor)).reverse++out
  let b := put q 8 new
  have a := readTagAt_runs (0 : Bank 12) 2 3 (by decide) (by decide) (by decide) s (marks v) tail rfl
  have e : put (put s 0 tail) 3 ((marks v).reverse ++ s 3) = q := by
    simp only [show s 3 = [] from rfl,List.append_nil,marks_rev]
    funext j
    fin_cases j <;> rfl
  rw [e,marks_len] at a
  have fit (j : Fin 3) : reg j ≤ M := by
    fin_cases j
    · exact hv
    · exact ha
    · exact Nat.zero_le _
  obtain ⟨u,hu,B⟩ := writeTruthRows_runs anchoredRow reg q (by intro i; fin_cases i <;> rfl)
    rfl rfl M fit (by decide)
  have B' : (writeTruthRows anchoredRow).Run q u b := by
    simpa only [b,new,anchoredRow,reg,positiveRow,numericCNFWire,List.map_cons,List.map_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,show q 8 = out from rfl] using B
  have C := clear_run (3 : Bank 12) b
  have endForm : put b 3 [] = anchorStore tail anchor new := by
    funext j
    fin_cases j <;> rfl
  rw [show b 3 = marks v from rfl,marks_len,endForm] at C
  change u ≤ (24*M+25)*1+1 at hu
  exact ⟨_,by omega,Block.seq_run a (Block.seq_run B' C)⟩

def emitAnchorEdges : Block 12 := Block.loop (nonempty 0) emitAnchoredEdge

/-- Read a stream of actual candidate vertex IDs, emitting an edge from
each into the crown attachment point in the held anchor register. -/
theorem emitAnchorEdges_runs (xs : List Nat) (anchor M : Nat) (out : Word)
    (fits : ∀ v ∈ xs, v ≤ M) (ha : anchor ≤ M) :
    ∃ t ≤ (29*M+31)*xs.length+1,
      emitAnchorEdges.Run (anchorStore (endpointWire xs) anchor out) t
        (anchorStore [] anchor ((numericCNFWire (xs.map (fun v => positiveRow v anchor))).reverse++out)) := by
  induction xs generalizing out with
  | nil =>
    simpa only [endpointWire,List.flatMap_nil,List.length_nil,Nat.mul_zero,Nat.zero_add,List.map_nil,
      numericCNFWire,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, emitAnchorEdges.Run (anchorStore [] anchor out) t (anchorStore [] anchor out)
        from ⟨1,le_rfl,Block.loop_done rfl⟩)
  | cons v xs ih =>
    obtain ⟨u,hu,A⟩ := emitAnchoredEdge_runs v anchor M (endpointWire xs) out (fits v List.mem_cons_self) ha
    obtain ⟨t,ht,B⟩ := ih ((numericRowWire (positiveRow v anchor)).reverse++out)
      (fun q hq => fits q (List.mem_cons_of_mem _ hq))
    have active : nonempty 0 (tops (anchorStore (ordinalField v++endpointWire xs) anchor out)) = true := by
      change ((StackLookup.field (marks v)++endpointWire xs).head?).isSome = true
      cases v <;> rfl
    have run := Block.loop_step active A B
    refine ⟨u+t+1,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · simpa only [emitAnchorEdges,endpointWire,List.flatMap_cons,numericCNFWire,List.map_cons,
        List.reverse_append,List.append_assoc] using run

/-- The common numbering orders every attachment edge with the old
vertex first. This equality covers both sides of the inner rectangle. -/
theorem rectangleAttachmentRows (start : Nat) (left right : List Nat)
    (l : ∀ x ∈ left, x ≤ start) (r : ∀ x ∈ right, x ≤ start+2) :
    (rectEdges start left right).map (fun e => [e.1,e.2]) =
      [positiveRow start (start+1),positiveRow (start+1) (start+2)] ++
        left.map (fun v => positiveRow v start) ++ right.map (fun v => positiveRow v (start+2)) := by
  unfold rectEdges
  rw [List.map_append,List.map_append,List.map_map,List.map_map]
  have A : left.map ((fun e : RawEdge => [e.1,e.2]) ∘ (positiveEdge · start)) =
      left.map (fun v => positiveRow v start) := by
    apply List.map_congr_left
    intro x hx
    simp [positiveEdge,positiveRow,Nat.min_eq_left (l x hx),Nat.max_eq_right (l x hx)]
  have B : right.map ((fun e : RawEdge => [e.1,e.2]) ∘ positiveEdge (start+2)) =
      right.map (fun v => positiveRow v (start+2)) := by
    apply List.map_congr_left
    intro x hx
    simp [positiveEdge,positiveRow,Nat.min_eq_right (r x hx),Nat.max_eq_left (r x hx)]
  rw [A,B]
  simp [positiveRow,positiveEdge]

#print axioms emitAnchorEdges_runs
#print axioms rectangleAttachmentRows

end WidthPaper.ReductionComplete.Normalize

