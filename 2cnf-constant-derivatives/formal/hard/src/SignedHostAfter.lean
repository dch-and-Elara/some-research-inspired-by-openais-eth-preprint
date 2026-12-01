import SignedFirstCommon
import SchedulePullBackward
import NumberedSourceLift

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

private abbrev left := firstBanks 12 0
private abbrev right := nextBanks 12 0

def vectorTape (d : Nat) : Bank (d+16) := nextBanks d 14 (right 0)

private def vectorAfter {d : Nat} (table vertex : Bank d) : Block (d+16) :=
  (pullBackward table (left 0) (left 1) (left 9)).seq
    ((pullBank vertex (left 4) (left 9)).seq (liftBlock (nextBanks d 14) hostVectorBlock))

private theorem vectorTape_read (v : Nat) (out : Word) :
    hostVectorStore [] v out (right 0) = out := rfl

def vectorCost (bags : List (List Nat)) (v M : Nat) : Nat :=
  9*(bagTable bags).length+3+(6*v+2)+(9*M+44)*(bags.map List.length).sum+8*bags.length+1

private theorem vectorAfter_runs {d : Nat} (s : Store d) (table vertex : Bank d)
    (bags : List (List Nat)) (v M : Nat)
    (raw : s table = (bagTable bags).reverse) (id : s vertex = marks v)
    (fit : ∀ b ∈ bags, ∀ i ∈ b, i ≤ M) :
    ∃ t ≤ vectorCost bags v M,
      (vectorAfter table vertex).Run (twoStores s (fun _ : Bank 14 => [])) t
        (twoStores s (hostVectorStore [] v (bags.map (fun b => decide (v ∈ b))).reverse)) := by
  let w := bagTable bags
  let blank : Store 14 := fun _ => []
  let q := put blank (left 0) w
  have A := pullBackward_runs table (left 0) (left 1) (left 9)
    (by decide) (by decide) s blank rfl rfl
  simp only [raw,List.reverse_reverse,List.length_reverse,show blank (left 0) = [] from rfl,
    List.append_nil] at A
  have B := pullBank_runs vertex (left 4) (left 9) (by decide) s q rfl
  have fmt : put q (left 4) (marks v) = hostVectorStore w v [] := by
    funext i
    fin_cases i <;> rfl
  simp only [id,marks_len,show q (left 4) = [] from rfl,List.append_nil,fmt] at B
  obtain ⟨u,hu,C⟩ := hostVectorBlock_runs bags v M [] fit
  rw [List.append_nil] at C
  refine ⟨(9*w.length+3)+((6*v+2)+u),?_,Block.seq_run A (Block.seq_run B (lift_next_run s C))⟩
  change _ ≤ 9*w.length+3+(6*v+2)+(9*M+44)*(bags.map List.length).sum+8*bags.length+1
  omega

private def commonAfter {d : Nat} (a b : Bank d) : Block (d+14) :=
  (pullBackward a (0 : Bank 12) 6 9).seq
    ((pullBackward b (1 : Bank 12) 6 9).seq (liftBlock (nextBanks d 12) commonHostBlock))

private theorem commonAfter_runs {d : Nat} (s : Store d) (a b : Bank d) (xs ys : Word)
    (x : s a = xs.reverse) (y : s b = ys.reverse) :
    let h := firstCommon xs ys
    (commonAfter a b).Run (twoStores s (fun _ : Bank 12 => []))
      ((9*xs.length+3)+((9*ys.length+3)+(3*h+1)))
      (twoStores s (commonStore (xs.drop h) (ys.drop h) h)) := by
  dsimp only
  let z : Store 12 := fun _ => []
  let q := put z 0 xs
  have A := pullBackward_runs a (0 : Bank 12) 6 9 (by decide) (by decide) s z rfl rfl
  simp only [x,List.length_reverse,List.reverse_reverse,show z 0 = [] from rfl,List.append_nil] at A
  have B := pullBackward_runs b (1 : Bank 12) 6 9 (by decide) (by decide) s q rfl rfl
  have fmt : put q 1 ys = commonStore xs ys 0 := by
    funext i
    fin_cases i <;> rfl
  simp only [y,List.length_reverse,List.reverse_reverse,show q 1 = [] from rfl,List.append_nil,fmt] at B
  have C := commonHostBlock_runs xs ys 0
  dsimp only at C
  rw [Nat.zero_add] at C
  exact Block.seq_run A (Block.seq_run B (lift_next_run s C))

def pairHostWork (d : Nat) : Nat := d+16+16+14

def pairHostBank (d : Nat) : Bank (pairHostWork d) := nextBanks (d+16+16) 12 3

/-- Fixed finite-state code for one host query without a host or membership table as input. -/
def pairHostAfter {d : Nat} (table u v : Bank d) : Block (pairHostWork d) :=
  let a := firstBanks d 14
  let q : Block (d+16) := vectorAfter table u
  let r : Block (d+16+16) := @liftBlock (d+16) (d+16+16) (firstBanks (d+16) 14) q
  let whole : Block (d+16+16) := r.seq (vectorAfter (a table) (a v))
  let add : Block (pairHostWork d) :=
    @liftBlock (d+16+16) (pairHostWork d) (firstBanks (d+16+16) 12) whole
  add.seq (commonAfter (firstBanks (d+16) 14 (vectorTape d)) (vectorTape (d+16)))

def pairHostCost (bags : List (List Nat)) (u v M : Nat) : Nat :=
  vectorCost bags u M+vectorCost bags v M+21*bags.length+7

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem pairHostAfter_runs {d : Nat} (s : Store d) (table u v : Bank d)
    (bags : List (List Nat)) (i j M : Nat) (pos : firstCommon
      (bags.map (fun b => decide (i ∈ b))) (bags.map (fun b => decide (j ∈ b))) ≤ bags.length)
    (raw : s table = (bagTable bags).reverse) (x : s u = marks i) (y : s v = marks j)
    (fit : ∀ b ∈ bags, ∀ i ∈ b, i ≤ M) :
    let a := fun _ : Bank 14 => ([] : Word)
    let b := fun _ : Bank 12 => ([] : Word)
    let src := @twoStores (d+16+16) 12 (@twoStores (d+16) 14 (@twoStores d 14 s a) a) b
    ∃ t ≤ pairHostCost bags i j M, ∃ q : Store (pairHostWork d),
      (pairHostAfter table u v).Run src t q ∧
      q (pairHostBank d) = marks (firstCommon
        (bags.map (fun b => decide (i ∈ b))) (bags.map (fun b => decide (j ∈ b)))) := by
  dsimp only
  let a : Store 14 := fun _ => []
  let b : Store 12 := fun _ => []
  let xs := bags.map (fun b => decide (i ∈ b))
  let ys := bags.map (fun b => decide (j ∈ b))
  let p := hostVectorStore [] i xs.reverse
  let q := hostVectorStore [] j ys.reverse
  let host := firstCommon xs ys
  obtain ⟨l,hl,X⟩ := vectorAfter_runs s table u bags i M raw x fit
  let ss : Store (d+16) := twoStores s p
  obtain ⟨r,hr,Y⟩ := vectorAfter_runs ss (firstBanks d 14 table) (firstBanks d 14 v) bags j M
    ((twoStores_left ..).trans raw) ((twoStores_left ..).trans y) fit
  let last : Store (d+16+16) := @twoStores (d+16) 14 ss q
  let xsBank := firstBanks (d+16) 14 (vectorTape d)
  let ysBank := vectorTape (d+16)
  have xw : last xsBank = xs.reverse :=
    (@twoStores_left (d+16) 14 ss q (vectorTape d)).trans
      ((@twoStores_right d 14 s p (right 0)).trans (vectorTape_read i xs.reverse))
  have yw : last ysBank = ys.reverse :=
    (@twoStores_right (d+16) 14 ss q (right 0)).trans (vectorTape_read j ys.reverse)
  have Z := commonAfter_runs last xsBank ysBank xs ys xw yw
  have X' := lift_first_run a X
  have A := Block.seq_run (lift_first_run b (Block.seq_run X' Y)) Z
  have lenx : xs.length = bags.length := List.length_map _
  have leny : ys.length = bags.length := List.length_map _
  refine ⟨l+r+((9*xs.length+3)+((9*ys.length+3)+(3*host+1))),?_,_,A,?_⟩
  · change host ≤ bags.length at pos
    unfold pairHostCost
    omega
  · exact (twoStores_right ..).trans rfl

private theorem numericVector_eq (old : PathInstance) (v : Fin old.n) :
    ((old.bags.map (List.map Fin.val)).map (fun b => decide (v.val ∈ b))) =
      List.ofFn (fun t : Fin old.bags.length => decide (v ∈ oldBagsOf old t)) := by
  rw [List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map,Function.comp_def,List.getElem_ofFn]
    congr 1
    ext
    unfold oldBagsOf
    rw [List.mem_toFinset]
    constructor
    · intro he
      obtain ⟨x,hx,hxv⟩ := List.mem_map.mp he
      have eq : x = v := Fin.ext hxv
      subst x
      exact hx
    · intro he
      exact List.mem_map.mpr ⟨v,he,rfl⟩

set_option maxHeartbeats 1600000 in
/-- Physically compute the exact host of an edge from the old bag tape and endpoints. -/
theorem pairHostExact_runs {d : Nat} (s : Store d) (table u v : Bank d) (old : PathInstance)
    (path : old.ValidPath) (unit : old.UnitFree)
    (i : Fin (ordered (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)).length) :
    let e := (ordered (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path))[i]
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let bags := old.bags.map (List.map Fin.val)
    s table = (bagTable bags).reverse → s u = marks e.1.val → s v = marks e.2.val →
    let a := fun _ : Bank 14 => ([] : Word)
    let b := fun _ : Bank 12 => ([] : Word)
    let src := @twoStores (d+16+16) 12 (@twoStores (d+16) 14 (@twoStores d 14 s a) a) b
    ∃ t ≤ pairHostCost bags e.1.val e.2.val old.n, ∃ q : Store (pairHostWork d),
      (pairHostAfter table u v).Run src t q ∧ q (pairHostBank d) = marks (H.host i).val := by
  dsimp only
  intro raw x y
  let e := (ordered (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path))[i]
  let bags := old.bags.map (List.map Fin.val)
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  have eq : firstCommon (bags.map (fun b => decide (e.1.val ∈ b)))
      (bags.map (fun b => decide (e.2.val ∈ b))) = (H.host i).val := by
    rw [numericVector_eq old e.1,numericVector_eq old e.2]
    exact exactEarliestHost (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path) (oldEdges_loopless old unit) i
  have size : (H.host i).val ≤ bags.length := by simpa only [bags,List.length_map] using (H.host i).isLt.le
  have fit (b : List Nat) (hb : b ∈ bags) (k : Nat) (hk : k ∈ b) : k ≤ old.n := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hk
    exact v.isLt.le
  obtain ⟨t,ht,q,replay,host⟩ := pairHostAfter_runs s table u v bags e.1.val e.2.val old.n
    (eq.trans_le size) raw x y fit
  exact ⟨t,ht,q,replay,host.trans (congrArg marks eq)⟩

#print axioms pairHostAfter_runs
#print axioms pairHostExact_runs

end WidthPaper.ReductionComplete.Normalize
