import DenseKeySortProgram
import DenseSortedLoop
import DenseSortedSpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

def sortState (unread dict : Word) : Store 12 := fun j =>
  if j = 8 then unread else if j = 9 then dict else []

private theorem move_exact (i j : Bank 12) (ne : i ≠ j) (s : Store 12)
    (src : Word) (a : s i = src) (b : s j = []) (z : Store 12)
    (view : put (put s i []) j src.reverse = z) :
    (move i j).Run s (3*src.length+1) z := by
  have h := move_run i j (Ne.symm ne) s
  simpa only [a,b,List.append_nil,view] using h

theorem insert_count (key : Nat) (ys : List Nat) :
    (insertUnique key ys).length ≤ ys.length+1 := by
  induction ys with
  | nil => exact le_rfl
  | cons y ys ih =>
    by_cases e : y < key
    · simp only [insertUnique,if_pos e,List.length_cons]; omega
    · by_cases f : key < y <;> simp [insertUnique,e,f]

theorem numericKeys_length (xs : List Nat) (U : Nat)
    (cap : ∀ x ∈ xs, (StackHeader.payload x).length ≤ U) :
    (numericKeys xs).length ≤ xs.length*(2*U+1) := by
  induction xs with
  | nil => simp [numericKeys]
  | cons x xs ih =>
    have a := cap x (by simp)
    have b := ih (fun y hy => cap y (by simp [hy]))
    simp only [numericKeys_cons,List.length_cons,List.length_append,field_length,Nat.add_mul,Nat.one_mul]
    omega

def sortStepCost (U M : Nat) : Nat :=
  (24*U+40)*(M+1)+5*U+7+12*((M+1)*(2*U+1))

theorem sortStep_runs (key : Nat) (rest ys : List Nat) (U M : Nat)
    (kc : (StackHeader.payload key).length ≤ U)
    (cap : ∀ y ∈ ys, (StackHeader.payload y).length ≤ U) (size : ys.length ≤ M) :
    ∃ t ≤ sortStepCost U M,
      sortStep.Run (sortState (numericKeys (key::rest)) (numericKeys ys)) t
        (sortState (numericKeys rest) (numericKeys (insertUnique key ys))) := by
  let k := StackHeader.payload key
  let w := numericKeys ys
  let orig := sortState (numericKeys (key::rest)) w
  let base := sortState (numericKeys rest) []
  let final := numericKeys (insertUnique key ys)
  let m₁ := put (sortState (numericKeys rest) w) 7 k.reverse
  let m₂ := put (sortState (numericKeys rest) w) 3 k
  let m₃ := put (put base 3 k) 7 w.reverse
  let m₄ := insertStore base w k [] []
  let m₅ := insertStore base final [] [] []
  let m₆ := put base 7 final.reverse
  have a := readTagAt_runs 8 2 7 (by decide) (by decide) (by decide) orig k (numericKeys rest) rfl
  have ea : put (put orig 8 (numericKeys rest)) 7 (k.reverse++orig 7) = m₁ := by
    funext j; fin_cases j <;> simp [orig,m₁,sortState,put]
  rw [ea] at a
  have b : (move (k:=12) 7 3).Run m₁ (3*k.length+1) m₂ := by
    have r := move_exact 7 3 (by decide) m₁ k.reverse rfl rfl m₂ ?_
    · simpa only [List.length_reverse] using r
    · funext j; fin_cases j <;> simp [m₁,m₂,sortState,put]
  have c := move_exact 9 7 (by decide) m₂ w rfl rfl m₃ (by funext j; fin_cases j <;> rfl)
  have d : (move (k:=12) 7 0).Run m₃ (3*w.length+1) m₄ := by
    have r := move_exact 7 0 (by decide) m₃ w.reverse rfl rfl m₄ ?_
    · simpa only [List.length_reverse] using r
    · funext j; fin_cases j <;> simp [m₃,m₄,base,sortState,insertStore,put]
  obtain ⟨u,hu,e⟩ := insertLoaded_runs base key ys U kc cap
  have f := move_exact 0 7 (by decide) m₅ final rfl rfl m₆ (by funext j; fin_cases j <;> rfl)
  have g : (move (k:=12) 7 9).Run m₆ (3*final.length+1)
      (sortState (numericKeys rest) final) := by
    have r := move_exact 7 9 (by decide) m₆ final.reverse rfl rfl (sortState (numericKeys rest) final) ?_
    · simpa only [List.length_reverse] using r
    · funext j; fin_cases j <;> simp [m₆,base,sortState,put]
  have run := Block.seq_run a (Block.seq_run b (Block.seq_run c
    (Block.seq_run d (Block.seq_run e (Block.seq_run f g)))))
  refine ⟨_,?_,run⟩
  have ff : ∀ v ∈ insertUnique key ys, (StackHeader.payload v).length ≤ U := by
    intro v hv
    rcases (mem_insertUnique key v ys).mp hv with rfl | h
    · exact kc
    · exact cap _ h
  have c₁ : w.length ≤ (M+1)*(2*U+1) :=
    (numericKeys_length ys U cap).trans (Nat.mul_le_mul_right _ (by omega))
  have c₂ : final.length ≤ (M+1)*(2*U+1) :=
    (numericKeys_length _ U ff).trans (Nat.mul_le_mul_right _ (by
      have h := insert_count key ys
      omega))
  have c₃ := hu.trans (Nat.mul_le_mul_left (24*U+40) (Nat.add_le_add_right size 1))
  unfold sortStepCost
  change k.length ≤ U at kc
  omega

def foldKeys (xs ys : List Nat) : List Nat :=
  xs.foldl (fun old key => insertUnique key old) ys

theorem sortLoop_runs (xs ys : List Nat) (U M : Nat)
    (size : xs.length+ys.length ≤ M)
    (src : ∀ x ∈ xs, (StackHeader.payload x).length ≤ U)
    (cap : ∀ y ∈ ys, (StackHeader.payload y).length ≤ U) :
    ∃ t ≤ (sortStepCost U M+1)*xs.length+1,
      (Block.loop (nonempty 8) sortStep).Run (sortState (numericKeys xs) (numericKeys ys)) t
        (sortState [] (numericKeys (foldKeys xs ys))) := by
  induction xs generalizing ys with
  | nil => exact ⟨1,by simp,Block.loop_done rfl⟩
  | cons k tail ih =>
    obtain ⟨a,ha,hr⟩ := sortStep_runs k tail ys U M (src k (by simp)) cap (by
      simp only [List.length_cons] at size
      omega)
    have size' : tail.length+(insertUnique k ys).length ≤ M := by
      have h := insert_count k ys
      simp only [List.length_cons] at size
      omega
    obtain ⟨b,hb,hb'⟩ := ih (insertUnique k ys) size'
      (fun x hx => src x (by simp [hx])) (fun y hy => by
        rcases (mem_insertUnique k y ys).mp hy with rfl | mem
        · exact src y (by simp)
        · exact cap y mem)
    have go : nonempty 8 (tops (sortState (numericKeys (k::tail)) (numericKeys ys))) = true := by
      change (numericKeys (k::tail)).head?.isSome = true
      rw [numericKeys_cons]
      cases StackHeader.payload k <;> rfl
    refine ⟨a+b+1,?_,Block.loop_step go hr hb'⟩
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

private theorem digit_cap (xs : List Nat) (i : Nat) (mem : i ∈ xs) :
    (StackHeader.payload i).length ≤ (numericKeys xs).length := by
  induction xs with
  | nil => simp at mem
  | cons h tail ih =>
    rw [numericKeys_cons,List.length_append,field_length]
    rcases List.mem_cons.mp mem with rfl | inside
    · omega
    · have fit := ih inside
      omega

private theorem count_cap (xs : List Nat) : xs.length ≤ (numericKeys xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons h tail ih =>
    simp only [numericKeys_cons,List.length_cons,List.length_append,field_length]
    omega

private theorem fold_cost_size (xs ys : List Nat) :
    (foldKeys xs ys).length ≤ xs.length+ys.length := by
  induction xs generalizing ys with
  | nil => simp [foldKeys]
  | cons a xs ih =>
    have h := ih (insertUnique a ys)
    have c := insert_count a ys
    change (foldKeys xs (insertUnique a ys)).length ≤ (xs.length+1)+ys.length
    omega

theorem sortKeysProgram_runs (xs : List Nat) :
    let L := (numericKeys xs).length
    ∃ t ≤ (sortStepCost L L+1)*L+6*L+6*(L*(2*L+1))+5,
      sortKeysProgram.Runs (numericKeys xs) t (numericKeys (sortedIDs xs)) := by
  dsimp only
  let w := numericKeys xs
  let W := numericKeys (sortedIDs xs)
  let L := w.length
  let e := sortState [] []
  let start := put e 0 w
  let hold := put e 7 w.reverse
  have h₁ := move_exact 0 7 (by decide) start w rfl rfl hold (by funext j; fin_cases j <;> rfl)
  have h₂ : (move (k:=12) 7 8).Run hold (3*w.length+1) (sortState w []) := by
    have r := move_exact 7 8 (by decide) hold w.reverse rfl rfl (sortState w []) ?_
    · simpa only [List.length_reverse] using r
    · funext j; fin_cases j <;> simp [hold,e,sortState,put]
  have hcap : ∀ x ∈ xs, (StackHeader.payload x).length ≤ L := digit_cap xs
  have ncap : xs.length ≤ L := count_cap xs
  obtain ⟨t,ht,h₃⟩ := sortLoop_runs xs [] L L (by simpa using ncap) hcap (by simp)
  let s := sortState [] W
  let mid := put e 7 W.reverse
  have h₄ := move_exact 9 7 (by decide) s W rfl rfl mid (by funext j; fin_cases j <;> rfl)
  have h₅ : (move (k:=12) 7 1).Run mid (3*W.length+1) (put e 1 W) := by
    have r := move_exact 7 1 (by decide) mid W.reverse rfl rfl (put e 1 W) ?_
    · simpa only [List.length_reverse] using r
    · funext j; fin_cases j <;> simp [mid,e,sortState,put]
  have hr := Block.seq_run h₁ (Block.seq_run h₂ (Block.seq_run h₃ (Block.seq_run h₄ h₅)))
  have init : sortKeysBlock.machine.initial w = ⟨sortKeysBlock.entry,start⟩ := by
    unfold Machine.initial
    apply congrArg (fun st : Store 12 => (⟨sortKeysBlock.entry,st⟩ : Frame sortKeysBlock.machine))
    funext j
    fin_cases j <;> rfl
  have cap' : ∀ k ∈ sortedIDs xs, (StackHeader.payload k).length ≤ L := by
    intro k hk
    apply hcap k
    change k ∈ foldKeys xs [] at hk
    have sub (rs ys : List Nat) : k ∈ foldKeys rs ys → k ∈ rs ∨ k ∈ ys := by
      induction rs generalizing ys with
      | nil => simp [foldKeys]
      | cons x tail ih =>
        intro inside
        change k ∈ foldKeys tail (insertUnique x ys) at inside
        rcases ih _ inside with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · rcases (mem_insertUnique x k ys).mp h with rfl | mem
          · exact Or.inl List.mem_cons_self
          · exact Or.inr mem
    simpa only [List.mem_nil_iff,or_false] using sub xs [] hk
  have ncap' : (sortedIDs xs).length ≤ L := by
    have h := fold_cost_size xs []
    change (sortedIDs xs).length ≤ xs.length at h
    omega
  have wcap : W.length ≤ L*(2*L+1) :=
    (numericKeys_length _ L cap').trans (Nat.mul_le_mul_right _ ncap')
  have fit := Nat.mul_le_mul_left (sortStepCost L L+1) ncap
  let spent := 3*L+1+(3*L+1+(t+(3*W.length+1+(3*W.length+1))))
  refine ⟨spent,?_,.primitive ?_⟩
  · change t ≤ (sortStepCost L L+1)*xs.length+1 at ht
    change 3*L+1+(3*L+1+(t+(3*W.length+1+(3*W.length+1)))) ≤ _
    change _ ≤ (sortStepCost L L+1)*L+6*L+6*(L*(2*L+1))+5
    omega
  · change sortKeysBlock.machine.Runs (sortKeysBlock.machine.initial w) _ W
    rw [init]
    simpa only [put_here] using hr.physical

#print axioms sortStep_runs
#print axioms sortLoop_runs
#print axioms sortKeysProgram_runs

end WidthPaper.ReductionComplete.Normalize

