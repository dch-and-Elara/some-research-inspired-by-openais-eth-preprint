import ReadTwoCost
import ReadTwoEndpoint

namespace WidthPaper.ReadTwo

def frontierLimit : Nat := 2^(2^8)*2

theorem executableCompress_length (xs : Frontier) :
    (executableCompress xs).length ≤ frontierLimit := by
  let keys := (xs.map Prod.fst).dedup
  have h : keys.length ≤ Fintype.card Key := by
    classical
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup (xs.map Prod.fst))]
    exact Finset.card_le_univ _
  unfold executableCompress
  exact (List.length_filterMap_le _ _).trans (h.trans_eq key_count)

def executableCandidateWork : List Event → Frontier → Nat
  | [], _ => 0
  | e :: es, xs =>
    let ys := executableExpand e xs
    ys.length + executableCandidateWork es (executableCompress ys)

theorem executableCandidateWork_le (es : List Event) (xs : Frontier)
    (h : xs.length ≤ frontierLimit) :
    executableCandidateWork es xs ≤ es.length * (2*frontierLimit) := by
  induction es generalizing xs with
  | nil => simp [executableCandidateWork]
  | cons e es ih =>
    let ys := executableExpand e xs
    have hy : ys.length ≤ 2*frontierLimit := by
      change (executableExpand e xs).length ≤ 2*frontierLimit
      rw [executableExpand_eq]
      exact (one_event_expansion_length e xs).trans (Nat.mul_le_mul_left _ h)
    have ht := ih (executableCompress ys) (executableCompress_length ys)
    change ys.length + executableCandidateWork es (executableCompress ys) ≤
      (es.length+1) * (2*frontierLimit)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem rawExecutableCandidateWork_le (x : Raw2CNF) :
    executableCandidateWork (compiledEvents x) executableInitial ≤
      (9*x.word.length+3) * (2*frontierLimit) := by
  have h : executableInitial.length ≤ frontierLimit := by
    change 1 ≤ frontierLimit
    unfold frontierLimit
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  exact (executableCandidateWork_le _ _ h).trans
    (Nat.mul_le_mul_right _ (rawEncodedEvents_length x))

#print axioms executableCompress_length
#print axioms rawExecutableCandidateWork_le

end WidthPaper.ReadTwo

