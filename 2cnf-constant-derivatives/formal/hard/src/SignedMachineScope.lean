import SignedHostAfter
import ScheduleUnaryEqual
import SchedulePullPlan
import DenseRankClauseLoop

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def emptyStore (d : Nat) : Store d := fun _ => []

def rightStore {d k : Nat} (s : Store (d+k+2)) : Store k :=
  fun i => s (nextBanks d k i)

theorem split_right {d k : Nat} (s : Store (d+k+2)) (p : Store d)
    (h : ∀ j, s (firstBanks d k j) = p j) :
    s = twoStores p (rightStore s) := by
  funext j
  by_cases b : j.val < d+2
  · let i : Bank d := ⟨j.val,b⟩
    have eq : firstBanks d k i = j := Fin.ext rfl
    rw [← eq,twoStores_left,h]
  · let i : Bank k := ⟨j.val-(d+2),by have := j.isLt; omega⟩
    have eq : nextBanks d k i = j := Fin.ext (by
      change d+2+(j.val-(d+2)) = j.val
      omega)
    rw [← eq,twoStores_right]
    rfl

theorem twoStores_empty {d k : Nat} :
    twoStores (emptyStore d) (emptyStore k) = emptyStore (d+k+2) := by
  funext i
  simp [twoStores,emptyStore]

/-- Copy a result out of physically separate scratch banks. Clear the actual
scratch contents afterwards; the enclosing store is otherwise unchanged. -/
def extractScratch {d k : Nat} (src tmp : Bank k) (out : Bank d) : Block (d+k+2) :=
  (copyForward (nextBanks d k src) (firstBanks d k out) (nextBanks d k tmp)).seq
    (liftBlock (nextBanks d k) blankBanks)

theorem extractScratch_runs {d k : Nat} (src tmp : Bank k) (out : Bank d) (e : src ≠ tmp)
    (s : Store d) (q : Store k) (z : q tmp = []) (U : Nat) (b : boundedStore q U) :
    ∃ t ≤ 6*U+2+(3*U+1)*(k+2)+1,
      (extractScratch src tmp out).Run (twoStores s q) t
        (twoStores (put s out (q src++s out)) (emptyStore k)) := by
  let a := firstBanks d k
  let c := nextBanks d k
  have v := copyForward_runs (c src) (a out) (c tmp)
    (bank_groups_disjoint out src).symm (fun h => e (c.injective h))
    (bank_groups_disjoint out tmp) (twoStores s q) (by rwa [twoStores_right])
  simp only [a,c,twoStores_left,twoStores_right,twoStores_put_first] at v
  obtain ⟨w,hw,run⟩ := blankBanks_runs q U b
  have cap := b src
  refine ⟨6*(q src).length+2+w,by omega,?_⟩
  exact Block.seq_run v (lift_next_run (put s out (q src++s out)) run)

theorem right_growth {d k : Nat} {P : Block (d+k+2)}
    {s q : Store d} {t : Nat} {x : Store k}
    (h : P.Run (twoStores s (emptyStore k)) t (twoStores q x)) :
    boundedStore x t := by
  intro j
  have b := grow_on_bank h (nextBanks d k j)
  simpa only [twoStores_right,emptyStore,List.length_nil,Nat.zero_add] using b

def yesAt {k : Nat} (f : Bank k) (z : Tops k) : Bool := z f == some true

theorem yesAt_put {k : Nat} (j : Bank k) (s : Store k) (b : Bool) :
    yesAt j (tops (put s j (b::s j))) = b := by
  change ((put s j (b::s j) j).head? == some true) = b
  rw [put_here]
  cases b <;> rfl

theorem pop_cons_runs {k : Nat} (s : Store k) (j : Bank k) (b : Bool) :
    (changeOne j .pop).Run (put s j (b::s j)) 2 s := by
  simpa only [put_here,StackOp.apply,List.tail_cons,put_again,put_same] using
    (changeOne_run j .pop (put s j (b::s j)))

theorem put_commute {k : Nat} (s : Store k) (i j : Bank k) (x y : Word) (h : i ≠ j) :
    put (put s i x) j y = put (put s j y) i x := by
  funext a
  by_cases hi : a = i
  · subst a
    rw [put_other _ h,put_here,put_here]
  · by_cases hj : a = j
    · subst a
      rw [put_here,put_other _ hi,put_here]
    · rw [put_other _ hj,put_other _ hi,put_other _ hi,put_other _ hj]

theorem read_nonempty {k : Nat} (s : Store k) (i : Bank k) :
    nonempty i (tops s) = (s i).head?.isSome := rfl

theorem seq_after_test {k : Nat} {f : Bank k} {A B T : Block k} {s q r : Store k} {x y : Nat}
    (flag : Bool) (h : yesAt f (tops s) = flag) (a : (if flag then A else B).Run s x q)
    (b : T.Run q y r) :
    ((Block.test (yesAt f) A B).seq T).Run s ((x+1)+y) r := by
  cases flag
  · exact Block.seq_run (Block.test_no h a) b
  · exact Block.seq_run (Block.test_yes h a) b

open private WidthPaper.ReductionComplete.Normalize.vectorAfter
  WidthPaper.ReductionComplete.Normalize.vectorAfter_runs
  WidthPaper.ReductionComplete.Normalize.vectorTape_read
  WidthPaper.ReductionComplete.Normalize.commonAfter
  WidthPaper.ReductionComplete.Normalize.commonAfter_runs from SignedHostAfter

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- Frame-refined host solver: every original bank is preserved. -/
theorem pairHostFramed_runs {d : Nat} (s : Store d) (table u v : Bank d)
    (bags : List (List Nat)) (i j M : Nat)
    (pos : firstCommon (bags.map (fun b => decide (i ∈ b)))
      (bags.map (fun b => decide (j ∈ b))) ≤ bags.length)
    (raw : s table = (bagTable bags).reverse) (x : s u = marks i) (y : s v = marks j)
    (fit : ∀ b ∈ bags, ∀ i ∈ b, i ≤ M) :
    ∃ t ≤ pairHostCost bags i j M, ∃ w : Store 44,
      (pairHostAfter table u v).Run (twoStores s (emptyStore 44)) t (twoStores s w) ∧
      twoStores s w (pairHostBank d) =
        marks (firstCommon (bags.map (fun b => decide (i ∈ b))) (bags.map (fun b => decide (j ∈ b)))) := by
  let a := emptyStore 14
  let b := emptyStore 12
  let xs := bags.map (fun b => decide (i ∈ b))
  let ys := bags.map (fun b => decide (j ∈ b))
  let p := hostVectorStore [] i xs.reverse
  let q := hostVectorStore [] j ys.reverse
  let host := firstCommon xs ys
  obtain ⟨l,hl,X⟩ := WidthPaper.ReductionComplete.Normalize.vectorAfter_runs s table u bags i M raw x fit
  let ss : Store (d+16) := twoStores s p
  obtain ⟨r,hr,Y⟩ := WidthPaper.ReductionComplete.Normalize.vectorAfter_runs ss (firstBanks d 14 table) (firstBanks d 14 v) bags j M
    ((twoStores_left ..).trans raw) ((twoStores_left ..).trans y) fit
  let last : Store (d+16+16) := @twoStores (d+16) 14 ss q
  let xsBank := firstBanks (d+16) 14 (vectorTape d)
  let ysBank := vectorTape (d+16)
  have xw : last xsBank = xs.reverse :=
    (@twoStores_left (d+16) 14 ss q (vectorTape d)).trans
      ((@twoStores_right d 14 s p (nextBanks 12 0 0)).trans (WidthPaper.ReductionComplete.Normalize.vectorTape_read i xs.reverse))
  have yw : last ysBank = ys.reverse :=
    (@twoStores_right (d+16) 14 ss q (nextBanks 12 0 0)).trans (WidthPaper.ReductionComplete.Normalize.vectorTape_read j ys.reverse)
  have Z := WidthPaper.ReductionComplete.Normalize.commonAfter_runs last xsBank ysBank xs ys xw yw
  have X' := lift_first_run a X
  have A := Block.seq_run (lift_first_run b (Block.seq_run X' Y)) Z
  let comb : Store (d+46) := @twoStores (d+16+16) 12 last (commonStore (xs.drop host) (ys.drop host) host)
  have initial : @twoStores (d+16+16) 12 (@twoStores (d+16) 14 (@twoStores d 14 s a) a) b =
      twoStores s (emptyStore 44) := by
    funext j
    have oldest (h : j.val < d+2) : j.val < d+16+16+2 := by omega
    have older (h : j.val < d+2) : j.val < d+16+2 := by omega
    simp only [twoStores]
    by_cases low : j.val < d+2
    · simp only [low,oldest low,older low,dif_pos]
    · by_cases top : j.val < d+16+16+2
      · by_cases mid : j.val < d+16+2 <;> simp [top,mid,low,a,emptyStore]
      · simp [top,low,b,emptyStore]
  have final : comb = twoStores s (rightStore (d:=d) (k:=44) comb) := by
    apply split_right
    intro j
    change comb (firstBanks (d+16+16) 12 (firstBanks (d+16) 14 (firstBanks d 14 j))) = s j
    simp only [comb,last,ss,twoStores_left]
  change (pairHostAfter table u v).Run
    (@twoStores (d+16+16) 12 (@twoStores (d+16) 14 (@twoStores d 14 s a) a) b) _ comb at A
  rw [initial] at A
  have lenx : xs.length = bags.length := List.length_map _
  have leny : ys.length = bags.length := List.length_map _
  refine ⟨l+r+(9*xs.length+3+(9*ys.length+3+(3*host+1))),?_,rightStore comb,?_,?_⟩
  · change host ≤ bags.length at pos
    rw [lenx,leny]
    unfold pairHostCost
    omega
  · rw [← final]
    exact A
  · rw [← final]
    exact (twoStores_right ..).trans rfl

/-- Compare two input ordinals without touching the old registers. -/
def comparePulled {d : Nat} (u v : Bank d) : Block (d+14) :=
  (pullPlan (9 : Bank 12) [⟨u,3,by decide⟩,⟨v,4,by decide⟩]).seq
    (liftBlock (nextBanks d 12) (unaryEqualAt 3 4 (by decide) (by decide) (by decide)))

def equalityStore (i j : Nat) (flag : Word) : Store 12 :=
  put (put (put (emptyStore 12) 3 (marks i)) 4 (marks j)) 12 flag

theorem comparePulled_runs {d : Nat} (s : Store d) (u v : Bank d) (i j : Nat)
    (h : s u = marks i) (r : s v = marks j) :
    ∃ t ≤ 10*(i+j)+39,
      (comparePulled u v).Run (twoStores s (emptyStore 12)) t
        (twoStores s (equalityStore i j [decide (i=j)])) := by
  have A := pullPlan_runs (9 : Bank 12) [⟨u,3,by decide⟩,⟨v,4,by decide⟩] s (emptyStore 12) rfl
  change (pullPlan _ _).Run _ ((6*(s u).length+2+(6*(s v).length+2))+1)
    (twoStores s (put (put (emptyStore 12) 3 (s u++[])) 4 (s v++[]))) at A
  rw [h,r,marks_len,marks_len,List.append_nil,List.append_nil] at A
  let p := equalityStore i j []
  have z : put (put (emptyStore 12) 3 (marks i)) 4 (marks j) = p := by
    change _ = put _ 12 []
    exact (put_same ..).symm
  rw [z] at A
  obtain ⟨u,hu,B⟩ := unaryEqualAt_runs 3 4 (by decide) (by decide) (by decide) p i j rfl rfl rfl rfl
  rw [show p 12 = [] from rfl,show put p 12 [decide (i=j)] = equalityStore i j [decide (i=j)] from put_again ..] at B
  have cap := Nat.min_le_left i j
  exact ⟨_,by omega,Block.seq_run A (lift_next_run s B)⟩

#print axioms pairHostFramed_runs
#print axioms comparePulled_runs
#print axioms extractScratch_runs

end WidthPaper.ReductionComplete.Normalize

