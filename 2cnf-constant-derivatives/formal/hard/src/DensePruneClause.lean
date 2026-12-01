import DenseClauseConflict
import DenseConflictSpec
import DenseConflictFlags

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

def scanPairs : Block 12 :=
  Block.test high
    ((detect 0 1 (by decide)).seq
      (Block.test low ((detect 0 2 (by decide)).seq (detect 1 2 (by decide))) Block.skip))
    Block.skip

private theorem len_le_clause {n : Nat} (c : List (Literal n)) {l : Literal n} (h : l ∈ c) :
    (StackHeader.payload l.index.val).length ≤ (DenseInput.clauseRecord c).length := by
  have lit (x : Literal n) : (StackHeader.payload x.index.val).length ≤
      (DenseInput.literalRecord x).length := by
    have go (w : Word) : w.length ≤ (StackLookup.field w).length := by
      induction w with
      | nil => simp [StackLookup.field]
      | cons b bs ih => simp only [StackLookup.field,List.length_cons]; omega
    exact (go _).trans (by simp [DenseInput.literalRecord])
  have arr (xs : List (Literal n)) (hit : l ∈ xs) :
      (DenseInput.literalRecord l).length ≤ (xs.flatMap DenseInput.literalRecord).length := by
    induction xs with
    | nil => simp at hit
    | cons a as ih =>
      rcases List.mem_cons.mp hit with rfl | hit
      · simp
      · have rest := ih hit
        simp only [List.flatMap_cons,List.length_append]
        omega
  have fit := (lit l).trans (arr c h)
  simp only [DenseInput.clauseRecord,List.length_append]
  omega

def clauseState (input acc : Word) : Store 12 :=
  fun i => if i.val = 0 then input else if i.val = 13 then acc else []

/-- Scratch slot 7 is used only while reading. Bank 0 holds the unread
suffix and all remaining banks are reset between clause iterations. -/
def emptySlots (s : Store 12) : Store 12 :=
  fun j => if j.val = 0 ∨ j.val = 7 then s j else []

private theorem cost_a {n : Nat} (s : Store 12) (c : List (Literal n)) (tail : Word) :
    loadedClause (emptySlots s) c tail 10 = [] ∧ loadedClause (emptySlots s) c tail 11 = [] := by
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,rest⟩⟩⟩ <;> exact ⟨rfl,rfl⟩

/-- Workers preserve the source suffix and all loaded words. The list of
conflict bits on bank 1 is determined by the actual operands. -/
theorem scanPairs_runs {n : Nat} (input rest acc : Word) (c : List (Literal n)) (cap : c.length ≤ 3) :
    let s := loadedClause (clauseState input acc) c rest
    ∃ t ≤ 12*(DenseInput.clauseRecord c).length+34,
      scanPairs.Run s t (put s 1 (conflicts c)) := by
  dsimp only
  let A := fun (l : Literal n) => StackHeader.payload l.index.val
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,_ | ⟨e,es⟩⟩⟩⟩
  · have h : (loadedClause (n:=n) (clauseState input acc) [] rest) 1 = [] := rfl
    have run := Block.test_no (cond:=high) (yes:=(detect 0 1 (by decide)).seq
      (Block.test low ((detect 0 2 (by decide)).seq (detect 1 2 (by decide))) Block.skip))
        (s:=loadedClause (n:=n) (clauseState input acc) [] rest) (by simp [high,tops,loadedClause,afterHeader,clauseState]) (Block.skip_run _)
    simpa only [conflicts,← h,put_same] using (show ∃ t ≤ 12*(DenseInput.clauseRecord ([] : List (Literal n))).length+34,
      scanPairs.Run (loadedClause (n:=n) (clauseState input acc) [] rest) t (loadedClause (n:=n) (clauseState input acc) [] rest)
      from ⟨2,by omega,run⟩)
  · have h : (loadedClause (clauseState input acc) [a] rest) 1 = [] := rfl
    have run := Block.test_no (cond:=high) (yes:=(detect 0 1 (by decide)).seq
      (Block.test low ((detect 0 2 (by decide)).seq (detect 1 2 (by decide))) Block.skip))
        (s:=loadedClause (clauseState input acc) [a] rest) (by simp [high,tops,loadedClause,afterHeader,filled,signBank,idBank,clauseState,put]) (Block.skip_run _)
    simpa only [conflicts,← h,put_same] using (show ∃ t ≤ 12*(DenseInput.clauseRecord [a]).length+34,
      scanPairs.Run (loadedClause (clauseState input acc) [a] rest) t (loadedClause (clauseState input acc) [a] rest)
      from ⟨2,by omega,run⟩)
  · let s := loadedClause (clauseState input acc) [a,b] rest
    obtain ⟨u,hu,h⟩ := detect_runs 0 1 (by decide) s a b (by simp [s,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put])
      (by simp [s,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put]) rfl rfl rfl rfl
    have K : (Block.test low ((detect 0 2 (by decide)).seq (detect 1 2 (by decide))) Block.skip).Run
        (put s 1 [pairConflict a b]) 2 (put s 1 [pairConflict a b]) :=
      Block.test_no (cond:=low) (by simp [low,tops,s,loadedClause,afterHeader,filled,signBank,idBank,clauseState,put]) (Block.skip_run _)
    have out := Block.test_yes (cond:=high) (no:=Block.skip) (by simp [high,tops,s,loadedClause,afterHeader,filled,signBank,idBank,clauseState,put]) (Block.seq_run h K)
    have fit := len_le_clause [a,b] (l:=a) (by simp)
    have hu' : u ≤ 4*min (A a).length (A b).length+10 := by
      simpa [A,s,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put] using hu
    have hm := min_le_left (A a).length (A b).length
    exact ⟨u+2+1,by dsimp [A] at hm hu'; omega,out⟩
  · let s := loadedClause (clauseState input acc) [a,b,d] rest
    let sa := put s 1 [pairConflict a b]
    let sb := put s 1 [pairConflict a d,pairConflict a b]
    obtain ⟨u,hu,h⟩ := detect_runs 0 1 (by decide) s a b (by simp [s,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put])
      (by simp [s,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put]) rfl rfl rfl rfl
    obtain ⟨v,hv,k⟩ := detect_runs 0 2 (by decide) sa a d (by simp [sa,s,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put])
      (by simp [sa,s,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put]) rfl rfl rfl rfl
    have eq : put sa 1 ((d == CNFTrace.opposite a)::sa 1) = sb := by simp [sa,sb,pairConflict]
    rw [eq] at k
    obtain ⟨w,hw,m⟩ := detect_runs 1 2 (by decide) sb b d (by simp [sb,s,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put])
      (by simp [sb,s,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put]) rfl rfl rfl rfl
    have endEq : put sb 1 ((d == CNFTrace.opposite b)::sb 1) = put s 1 (conflicts [a,b,d]) := by
      simp [sb,conflicts,pairConflict]
    rw [endEq] at m
    have out := Block.test_yes (cond:=high) (no:=Block.skip) (by simp [high,tops,s,loadedClause,afterHeader,filled,signBank,idBank,clauseState,put])
      (Block.seq_run h (Block.test_yes (cond:=low) (no:=Block.skip) (by simp [low,tops,s,loadedClause,afterHeader,filled,signBank,idBank,clauseState,put]) (Block.seq_run k m)))
    have la := len_le_clause [a,b,d] (l:=a) (by simp)
    have lb := len_le_clause [a,b,d] (l:=b) (by simp)
    have hu' : u ≤ 4*min (A a).length (A b).length+10 := by
      simpa [A,s,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put] using hu
    have hv' : v ≤ 4*min (A a).length (A d).length+10 := by
      simpa [A,sa,s,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put] using hv
    have hw' : w ≤ 4*min (A b).length (A d).length+10 := by
      simpa [A,sb,s,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put] using hw
    have h₁ := min_le_left (A a).length (A b).length
    have h₂ := min_le_left (A a).length (A d).length
    have h₃ := min_le_left (A b).length (A d).length
    exact ⟨u+(v+w+1)+1,by dsimp [A] at hu' hv' hw' h₁ h₂ h₃; omega,out⟩
  · simp at cap

#print axioms scanPairs_runs

end WidthPaper.ReductionComplete.Normalize

