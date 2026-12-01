import AddressEncodeArity
import DenseCollectKeys
import DensePhysicalCopy

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def keyRowState (input : Word) (width : Nat) (result : Word) : Store 12 :=
  put (put (clauseState input []) 1 (marks (width+1))) 11 result

private def zeroDest (j : Bank 12) : Option (Bool → Bool) :=
  if j = 7 then some (fun _ => false) else none

private def zeroFill : Block 12 := all 10 zeroDest

private theorem zeroFill_runs (s : Store 12) :
    zeroFill.Run s (3*(s 10).length+1)
      (put (put s 10 []) 7 (List.replicate (s 10).length false++s 7)) := by
  have r := all_run 10 zeroDest s
  have e : scanned 10 zeroDest s (s 10) [] =
      put (put s 10 []) 7 (List.replicate (s 10).length false++s 7) := by
    funext j
    by_cases h : j = 10
    · subst j
      rfl
    · rw [scanned_other _ _ h]
      by_cases k : j = 7 <;> simp [zeroDest,k,put,h,List.map_const']
  exact e ▸ r

private def closeRow : Block 12 :=
  (chargeBit false).seq (zeroFill.seq
    ((move 7 12).seq (emitKeyAt 12 11 2 (by decide) (by decide) (by decide))))

private def codeScratch : List (Bank 12) := [2,3,4,5,6,7,8,9,10,12,13]

def codeOneRow : Block 12 :=
  readClause.seq ((copyForward 1 10 12).seq ((chargeBit true).seq
    (encodeByArity.seq (closeRow.seq (clearSlots codeScratch)))))

private theorem loadKeyRow (c : List RankedLiteral) (tail out : Word) (width : Nat) :
    let s := rankLoaded (keyRowState (rankedClauseWord c++tail) width out) c tail
    slotView c s ∧ s 0 = tail ∧ s 1 = marks (width+1) ∧ s 2 = [c.length % 2 == 1] ∧
      s 13 = [c.length / 2 == 1] ∧ s 7 = [] ∧ s 10 = [] ∧ s 11 = out ∧ s 12 = [] := by
  let s := rankLoaded (keyRowState (rankedClauseWord c++tail) width out) c tail
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,ds⟩⟩⟩ <;> fin_cases i <;>
      simp [slotLiteral,rankLoaded,rankFilled,afterHeader,keyRowState,clauseState,put,signBank,idBank]
  all_goals rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,ds⟩⟩⟩ <;> rfl

private theorem cleanKeyRow (s : Store 12) (input out : Word) (width : Nat)
    (h₀ : s 0 = input) (h₁ : s 1 = marks (width+1)) (h₁₁ : s 11 = out) :
    clearState s codeScratch = keyRowState input width out := by
  funext j
  fin_cases j <;> first | exact h₀ | exact h₁ | exact h₁₁ | rfl

private theorem sumBound (s : Store 12) (T : Nat)
    (h : ∀ i ∈ codeScratch, (s i).length ≤ T) :
    (codeScratch.map fun i => (s i).length).sum ≤ 11*T := by
  have fits (is : List (Bank 12)) (hv : ∀ i ∈ is, (s i).length ≤ T) :
      (is.map fun i => (s i).length).sum ≤ is.length*T := by
    induction is with
    | nil => simp
    | cons i rest ih =>
      have a := hv i List.mem_cons_self
      have b := ih (fun j hj => hv j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact fits codeScratch h

private theorem closeRow_runs (s : Store 12) (c : List RankedLiteral) (width : Nat)
    (fits : (rowKeyBits c).length ≤ width)
    (present : s 7 = (true::c.flatMap literalKeyBits).reverse)
    (left : s 10 = marks (width-(c.flatMap literalKeyBits).length))
    (zero : s 12 = []) :
    ∃ t ≤ 8*width+11, ∃ out, closeRow.Run s t out ∧
      out 0 = s 0 ∧ out 1 = s 1 ∧
      out 11 = (StackLookup.field (paddedRowKey width c)).reverse++s 11 := by
  let m := put (put s 10 (s 10).tail) 7 (false::s 7)
  let p := put (put m 10 []) 7 (List.replicate (m 10).length false++m 7)
  let q := put (put p 7 []) 12 ((p 7).reverse++p 12)
  have d := chargeBit_runs false s
  have fill := zeroFill_runs m
  have w₇ : p 7 = (paddedRowKey width c).reverse := by
    have remaining : (m 10).length = width-(rowKeyBits c).length := by
      change (s 10).tail.length = _
      rw [left,← List.drop_one,List.length_drop,marks_len]
      simp only [rowKeyBits,List.length_append,List.length_singleton]
      omega
    change List.replicate (m 10).length false++false::s 7 = _
    rw [remaining,present]
    simp only [paddedRowKey,rowKeyBits,List.reverse_cons,List.reverse_append,
      List.reverse_replicate,List.append_assoc,List.cons_append,List.nil_append]
  have mv := move_run (k:=12) 7 12 (by decide) p
  have q₁₂ : q 12 = paddedRowKey width c := by
    change (p 7).reverse ++ s 12 = _
    rw [w₇,List.reverse_reverse,zero,List.append_nil]
  have emit := emitKeyAt_runs 12 11 2 (by decide) (by decide) (by decide) q
  have keep : q 11 = s 11 := rfl
  rw [q₁₂,keep] at emit
  let out := put (put q 12 []) 11 ((StackLookup.field (paddedRowKey width c)).reverse++s 11)
  refine ⟨2+(3*(m 10).length+1+(3*(p 7).length+1+(2*(paddedRowKey width c).length+2))),
    ?_,out,Block.seq_run d (Block.seq_run fill (Block.seq_run mv emit)),rfl,rfl,put_here ..⟩
  have bound : (m 10).length ≤ width := by
    change (s 10).tail.length ≤ width
    rw [left,← List.drop_one,List.length_drop,marks_len]
    omega
  rw [w₇,List.length_reverse,paddedRowKey_len width c fits]
  omega

theorem codeOneRow_runs (c : List RankedLiteral) (cap : c.length ≤ 3)
    (tail out : Word) (width maxRank : Nat)
    (fits : (rowKeyBits c).length ≤ width) (small : ∀ l ∈ c, l.2 ≤ maxRank) :
    ∃ t ≤ 200*(rankedClauseWord c).length+600*width+400*maxRank+2100,
      codeOneRow.Run (keyRowState (rankedClauseWord c++tail) width out) t
        (keyRowState tail width ((StackLookup.field (paddedRowKey width c)).reverse++out)) := by
  let start := keyRowState (rankedClauseWord c++tail) width out
  obtain ⟨a,ha,parse⟩ := readRankedClause_runs start c cap tail rfl rfl
  let loaded := rankLoaded start c tail
  obtain ⟨view,src,limit,lo,hi,z₇,z₁₀,acc,z₁₂⟩ := loadKeyRow c tail out width
  change loaded 1 = _ at limit
  change loaded 10 = _ at z₁₀
  change loaded 11 = _ at acc
  change loaded 7 = _ at z₇
  have copy := copyForward_runs (1 : Bank 12) 10 12 (by decide) (by decide) (by decide) loaded z₁₂
  rw [limit,z₁₀,List.append_nil,marks_len] at copy
  let budget := put loaded 10 (marks (width+1))
  have first := chargeBit_runs true budget
  let base := put (put budget 10 (budget 10).tail) 7 (true::budget 7)
  have view' : slotView c base := by intro i; fin_cases i <;> exact view _
  obtain ⟨b,hb,body⟩ := encodeByArity_runs base c cap view' lo [] hi maxRank small
  let part := codedSlots base c (liveIndices c.length)
  have v (j : Bank 12) (h₇ : j ≠ 7) (h₁₀ : j ≠ 10) (hn : ∀ i, j ≠ idBank i) :
      part 7 = (c.flatMap literalKeyBits).reverse ++ base 7 ∧
        part 10 = (base 10).drop (c.flatMap literalKeyBits).length ∧ part j = base j := by
    have r := codedSlots_view base c (liveIndices c.length) j h₇ h₁₀ (fun i _ => hn i)
    simpa only [liveIndices_map c cap] using r
  have h₀ := v 0 (by decide) (by decide) (by intro i; fin_cases i <;> decide)
  have h₁ := v 1 (by decide) (by decide) (by intro i; fin_cases i <;> decide)
  have h₁₁ := v 11 (by decide) (by decide) (by intro i; fin_cases i <;> decide)
  have h₁₂ := v 12 (by decide) (by decide) (by intro i; fin_cases i <;> decide)
  have pad₇ : part 7 = (true::c.flatMap literalKeyBits).reverse := by
    rw [h₀.1,show base 7 = true::loaded 7 from rfl,z₇,List.reverse_cons]
  have pad₁₀ : part 10 = marks (width-(c.flatMap literalKeyBits).length) := by
    rw [h₀.2.1]
    change (marks (width+1)).tail.drop _ = _
    rw [← marks_cons,List.tail_cons]
    simp [marks]
  obtain ⟨d,hd,m,finish,m0,m1,m11⟩ := closeRow_runs part c width fits pad₇ pad₁₀ (h₁₂.2.2.trans z₁₂)
  have m₀ : m 0 = tail := m0.trans (h₀.2.2.trans src)
  have m₁ : m 1 = marks (width+1) := m1.trans (h₁.2.2.trans limit)
  have m₁₁ : m 11 = (StackLookup.field (paddedRowKey width c)).reverse++out := by
    rw [m11,h₁₁.2.2]
    exact congrArg (_ ++ ·) acc
  let V := a+(6*(width+1)+2+(2+(b+d)))
  have full := Block.seq_run parse (Block.seq_run copy (Block.seq_run first (Block.seq_run body finish)))
  have growth (j : Bank 12) (hj : j ∈ codeScratch) : (m j).length ≤ V := by
    have h := grow_on_bank full j
    have empty : start j = [] := by
      fin_cases j <;> first | rfl | exact False.elim ((by decide : _ ∉ codeScratch) hj)
    change (m j).length ≤ (start j).length+V at h
    simpa only [empty,List.length_nil,Nat.zero_add] using h
  obtain ⟨f,hf,reset⟩ := clearSlots_runs codeScratch m
  rw [cleanKeyRow m tail _ width m₀ m₁ m₁₁] at reset
  have all := sumBound m V growth
  change f ≤ 3*(codeScratch.map fun j => (m j).length).sum+11+1 at hf
  refine ⟨a+(6*(width+1)+2+(2+(b+(d+f)))),?_,
    Block.seq_run parse (Block.seq_run copy (Block.seq_run first (Block.seq_run body (Block.seq_run finish reset))))⟩
  dsimp [V] at all
  omega

#print axioms codeOneRow_runs

end WidthPaper.ReductionComplete.Normalize

