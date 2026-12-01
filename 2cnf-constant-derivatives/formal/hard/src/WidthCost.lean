import EncodedLine
import PositiveLine
import SourceCount

open Finset

namespace WidthPaper.FinalEmitter

/-- Size of the real target serialization in terms of numeric dimensions.
This caps both the final bit stream and the maximum serializer clock.
The definition charges every bag, even an empty one. -/
theorem poly_words_of_counts (x : PathInstance) (B : Nat)
    (hn : x.n ≤ B) (hk : x.budget ≤ B)
    (hc : x.clauses.length ≤ B) (hcount : x.bags.length ≤ B)
    (hb : ∀ b ∈ x.bags, b.length ≤ B) :
    x.word.length ≤ (4+5*B+B^2)*(2*(Nat.log 2 B+1)+1) := by
  have ht (xs : List Nat) (k : Nat) (h : ∀ m ∈ xs, m ≤ k) : xs.sum ≤ xs.length*k := by
    induction xs with
    | nil => simp
    | cons m xs ih =>
      have hm := h m (List.mem_cons_self ..)
      have hr := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have hm : (x.bags.map (fun b => 1+b.length)).sum ≤ B*(1+B) := by
    apply le_trans (ht _ (1+B) ?_)
    · simpa only [List.length_map] using Nat.mul_le_mul_right (1+B) hcount
    · intro d hd
      obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hd
      exact Nat.add_le_add_left (hb b hb') 1
  have hmass : Emitter.pathMass x ≤ 4+5*B+B^2 := by
    rw [Nat.mul_add,Nat.mul_one,← pow_two] at hm
    unfold Emitter.pathMass
    omega
  exact (Emitter.path_word_length x B hn hk hc hcount hb).trans
    (Nat.mul_le_mul_right _ hmass)

theorem numbered_clauses_bound (s : SAT3) (z : Bool) :
    (positiveInstance s z).clauses.length ≤ (positiveInstance s z).n^2 := by
  rw [positive_edges,List.length_map]
  let p := CanonicalTrace.source s
  let n := (CNFTrace.compile p z).finite.elems.card
  change (CNFTrace.orderedClauseList
    ((CNFTrace.compile p z).numbered (CNFTrace.numberOutput p z))).length ≤ n^2
  unfold CNFTrace.orderedClauseList
  apply (List.length_filter_le _ _).trans
  have h (xs : List (Fin n)) :
      (xs.flatMap (fun a => (List.finRange n).map (fun b => (a,b)))).length = xs.length*n := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  rw [h,List.length_finRange,pow_two]

theorem positive_serialized_width (s : SAT3) (z : Bool) :
    (positiveInstance s z).width ≤ (actualLine (CanonicalTrace.source s) z).bagBound-1 :=
  width_of_bag_bound _ _ (fun _ hb => positive_bag_bound _ _ _ hb)

end WidthPaper.FinalEmitter
