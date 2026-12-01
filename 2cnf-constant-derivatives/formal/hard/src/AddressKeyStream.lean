import AddressKeyRow
import AddressNormalizeStream
import DenseSortReplay

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def rankWireWidth (cs : List (List RankedLiteral)) : Nat := (rankRowsWord cs).length+2

private theorem literalKey_length (l : RankedLiteral) :
    (literalKeyBits l).length = l.2+3 := by
  simp only [literalKeyBits,List.length_cons,List.length_append,List.length_nil,List.length_replicate]

private theorem rankedLit_length (l : RankedLiteral) :
    (rankedLitWord l).length = 2*l.2+2 := by
  simp only [rankedLitWord,signedRankField,List.length_cons,field_length,marks_len]

theorem rowKey_length_le (c : List RankedLiteral) (h : c.length ≤ 3) :
    (rowKeyBits c).length ≤ (rankedClauseWord c).length+2 := by
  have step (xs : List RankedLiteral) :
      (xs.flatMap literalKeyBits).length ≤ (xs.flatMap rankedLitWord).length+xs.length := by
    induction xs with
    | nil => simp
    | cons l xs ih =>
      simp only [List.flatMap_cons,List.length_append,literalKey_length,rankedLit_length,List.length_cons]
      omega
  have run := step c
  simp only [rowKeyBits,rankedClauseWord,List.length_append,
    DenseInput.arityBits,List.length_cons,List.length_nil]
  omega

theorem rankedClause_len_le (cs : List (List RankedLiteral)) (c : List RankedLiteral) (h : c ∈ cs) :
    (rankedClauseWord c).length ≤ (rankRowsWord cs).length := by
  induction cs with
  | nil => simp at h
  | cons a as ih =>
    simp only [rankRowsWord,List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl | e
    · omega
    · have r := ih e
      unfold rankRowsWord at r
      omega

private theorem rankedField_le (c : List RankedLiteral) (l : RankedLiteral) (h : l ∈ c) :
    l.2 ≤ (rankedClauseWord c).length := by
  have k : l.2 ≤ (c.flatMap rankedLitWord).length := by
    induction c with
    | nil => simp at h
    | cons a cs ih =>
      simp only [List.flatMap_cons,List.length_append,rankedLit_length]
      rcases List.mem_cons.mp h with rfl | other
      · omega
      · have z := ih other
        omega
  simp only [rankedClauseWord,List.length_append,DenseInput.arityBits,
    List.length_cons,List.length_nil]
  omega

def codedRowsWord (width : Nat) (cs : List (List RankedLiteral)) : Word :=
  cs.flatMap (fun c => StackLookup.field (paddedRowKey width c))

def codeRows : Block 12 := Block.loop (nonempty 0) codeOneRow

theorem codeRows_runs (cs : List (List RankedLiteral)) (width : Nat) (acc : Word)
    (h : ∀ c ∈ cs, c.length ≤ 3) (fit : ∀ c ∈ cs, (rowKeyBits c).length ≤ width)
    (rank : ∀ c ∈ cs, ∀ l ∈ c, l.2 ≤ width) :
    ∃ t ≤ (1000*width+2301)*(rankRowsWord cs).length+1,
      codeRows.Run (keyRowState (rankRowsWord cs) width acc) t
        (keyRowState [] width ((codedRowsWord width cs).reverse++acc)) := by
  induction cs generalizing acc with
  | nil => exact ⟨1,by simp [rankRowsWord],Block.loop_done rfl⟩
  | cons c cs ih =>
    obtain ⟨a,ha,one⟩ := codeOneRow_runs c (h c List.mem_cons_self)
      (rankRowsWord cs) acc width width (fit c List.mem_cons_self) (rank c List.mem_cons_self)
    obtain ⟨b,hb,rest⟩ := ih ((StackLookup.field (paddedRowKey width c)).reverse++acc)
      (fun d hd => h d (List.mem_cons_of_mem _ hd)) (fun d hd => fit d (List.mem_cons_of_mem _ hd))
      (fun d hd => rank d (List.mem_cons_of_mem _ hd))
    have more : nonempty 0 (tops (keyRowState (rankedClauseWord c++rankRowsWord cs) width acc)) = true := rfl
    refine ⟨a+b+1,?_,?_⟩
    · have len : 1 ≤ (rankedClauseWord c).length := by simp [rankedClauseWord,DenseInput.arityBits]
      have gain := Nat.le_mul_of_pos_right (1000*width+2101) (by omega : 0 < (rankedClauseWord c).length)
      have aBound : a+1 ≤ (1000*width+2301)*(rankedClauseWord c).length := by
        rw [show 1000*width+2301 = 200+(1000*width+2101) by omega,Nat.add_mul]
        omega
      change b ≤ (1000*width+2301)*(cs.flatMap rankedClauseWord).length+1 at hb
      simp only [rankRowsWord,List.flatMap_cons,List.length_append,Nat.mul_add]
      omega
    · simpa only [rankRowsWord,codedRowsWord,List.flatMap_cons,List.reverse_append,
        List.append_assoc] using Block.loop_step more one rest

private def makeWidth : Block 12 :=
  (copyForward 0 12 10).seq ((countInto 12 [1]).seq
    ((changeOne 1 (.push true)).seq ((changeOne 1 (.push true)).seq (changeOne 1 (.push true)))))

private theorem makeWidth_runs (w : Word) :
    makeWidth.Run (clauseState w []) (9*w.length+9) (keyRowState w (w.length+2) []) := by
  let s := clauseState w []
  let m := put s 12 w
  have raw := copyForward_runs (0 : Bank 12) 12 10 (by decide) (by decide) (by decide) s rfl
  have a : (copyForward 0 12 10).Run s (6*w.length+2) m := by
    simpa only [m,show s 0 = w from rfl,show s 12 = [] from rfl,List.append_nil] using raw
  have b := countInto_run (12 : Bank 12) [1] m
  rw [show m 12 = w from put_here ..] at b
  let n := counted 12 [1] m
  have c := changeOne_run 1 (.push true) n
  let p := put n 1 (true::n 1)
  have d := changeOne_run 1 (.push true) p
  let q := put p 1 (true::p 1)
  have e := changeOne_run 1 (.push true) q
  have fin : put q 1 (StackOp.apply (.push true) (q 1)) = keyRowState w (w.length+2) [] := by
    funext j
    fin_cases j <;> first | rfl | simp [q,p,n,m,s,counted,put,keyRowState,clauseState,marks_cons,StackOp.apply]
  rw [fin] at e
  have run := Block.seq_run a (Block.seq_run b (Block.seq_run c (Block.seq_run d e)))
  have time : 6*w.length+2+(3*w.length+1+(2+(2+2))) = 9*w.length+9 := by omega
  rwa [time] at run

private def codeTable : Block 12 := makeWidth.seq (codeRows.seq ((clear 1).seq (move 11 1)))

def rowKeyProgram : Program := .primitive codeTable.machine

def physicalKeyCost (R : Nat) := 12*R+20+4*((1000*(R+2)+2301)*R+1)

theorem rowKeyProgram_runs (cs : List (List RankedLiteral)) (cap : ∀ c ∈ cs, c.length ≤ 3) :
    ∃ t ≤ physicalKeyCost (rankRowsWord cs).length,
      rowKeyProgram.Runs (rankRowsWord cs) t
        (numericKeys (cs.map (rowKeyNumber (rankWireWidth cs)))) := by
  let raw := rankRowsWord cs
  let width := rankWireWidth cs
  let W := codedRowsWord width cs
  have width₀ : width = raw.length+2 := rfl
  have h (c : List RankedLiteral) (hc : c ∈ cs) : (rowKeyBits c).length ≤ width :=
    (rowKey_length_le c (cap c hc)).trans (Nat.add_le_add_right (rankedClause_len_le cs c hc) 2)
  obtain ⟨u,hu,body⟩ := codeRows_runs cs width [] cap h
    (fun c hc l hl => (rankedField_le c l hl).trans
      ((rankedClause_len_le cs c hc).trans (by change raw.length ≤ width; rw [width₀]; omega)))
  have active : codeRows.Run (keyRowState raw width []) u (keyRowState [] width W.reverse) := by
    simpa only [raw,W,List.append_nil] using body
  have growth := grow_on_bank active 11
  have size : W.length ≤ u := by
    change W.reverse.length ≤ [].length+u at growth
    simpa only [List.length_reverse,List.length_nil,Nat.zero_add] using growth
  let out := keyRowState [] width W.reverse
  have erase := clear_run (k:=12) 1 out
  let mid := put out 1 []
  have finish := move_run (k:=12) 11 1 (by decide) mid
  rw [show mid 11 = W.reverse from rfl,show mid 1 = [] from rfl,
    List.length_reverse,List.reverse_reverse,List.append_nil] at finish
  have word : W = numericKeys (cs.map (rowKeyNumber width)) := by
    simp only [W,codedRowsWord,numericKeys,List.flatMap_map,Function.comp_def,rowKeyNumber_payload]
  -- Bank 1 still holds the common width after the scan. Consume it before
  -- returning the tagged key stream.
  let full := makeWidth.seq (codeRows.seq ((clear 1).seq (move 11 1)))
  have run := Block.seq_run (makeWidth_runs raw)
    (Block.seq_run active (Block.seq_run erase finish))
  have init : full.machine.initial raw = ⟨full.entry,clauseState raw []⟩ := by
    unfold Machine.initial
    apply congrArg (fun st : Store 12 => (⟨full.entry,st⟩ : Frame full.machine))
    funext j
    fin_cases j <;> rfl
  have storeOut : (put (put mid 11 []) 1 W) (1 : Bank 12) = W := put_here ..
  have runOut : full.machine.Runs ⟨full.entry,clauseState raw []⟩
      (9*raw.length+9+(u+(3*(out 1).length+1+(3*W.length+1))))
      (numericKeys (cs.map (rowKeyNumber width))) :=
    (storeOut.trans word) ▸ run.physical
  have widthCost : (out 1).length = raw.length+3 := by
    change (marks (width+1)).length = _
    rw [marks_len,width₀]
  refine ⟨9*raw.length+9+(u+(3*(out 1).length+1+(3*W.length+1))),?_,.primitive ?_⟩
  · change _ ≤ physicalKeyCost raw.length
    rw [widthCost]
    change u ≤ (1000*width+2301)*raw.length+1 at hu
    rw [width₀] at hu
    unfold physicalKeyCost
    omega
  · change full.machine.Runs (full.machine.initial raw) _ _
    rw [init]
    exact runOut

#print axioms rowKeyProgram_runs

end WidthPaper.ReductionComplete.Normalize

