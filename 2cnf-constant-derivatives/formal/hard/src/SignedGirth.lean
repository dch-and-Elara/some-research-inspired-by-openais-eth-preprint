import PortProperties

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift

variable {V : Type} [DecidableEq V] [Fintype V] {L : Nat}

def distance (B x y : Nat) : Nat :=
  if x ≤ y then y-x else B-x+y

private theorem distance_injective {B x : Nat} (hx : x < B) :
    Set.InjOn (distance B x) {y | y < B} := by
  intro a ha b hb eq
  change a < B at ha
  change b < B at hb
  unfold distance at eq
  split at eq <;> split at eq <;> omega

def around (B anchor x : Nat) (reverse : Bool) : Nat :=
  if reverse then distance B x anchor else distance B anchor x

private theorem around_injective {B x : Nat} (hx : x < B) (reverse : Bool) :
    Set.InjOn (fun y => around B x y reverse) {y | y < B} := by
  cases reverse
  · exact distance_injective hx
  · intro a ha b hb eq
    change a < B at ha
    change b < B at hb
    change distance B a x = distance B b x at eq
    unfold distance at eq
    split at eq <;> split at eq <;> omega

def cycleNeighbor (B x y : Nat) : Prop :=
  y = x+1 ∨ x = y+1 ∨ (y=0 ∧ x+1=B) ∨ (x=0 ∧ y+1=B)

private theorem neighbor_at_anchor {B x y : Nat} (large : 2 < B) (h : cycleNeighbor B x y) :
    ∃ reverse, around B x y reverse = 1 := by
  rcases h with h | h | ⟨hz,hl⟩ | ⟨hz,hl⟩
  · refine ⟨false,?_⟩
    unfold around distance
    simp only [Bool.false_eq_true, if_false]
    split <;> omega
  · refine ⟨true,?_⟩
    unfold around distance
    simp only [if_true]
    split <;> omega
  · refine ⟨false,?_⟩
    unfold around distance
    simp only [Bool.false_eq_true, if_false]
    split <;> omega
  · refine ⟨true,?_⟩
    unfold around distance
    simp only [if_true]
    split <;> omega

private theorem around_neighbor {B a x y : Nat} (ha : a < B) (hx : x < B) (hy : y < B)
    (reverse : Bool) (low : 0 < around B a x reverse)
    (high : around B a x reverse + 1 < B) (hn : cycleNeighbor B x y) :
    around B a y reverse + 1 = around B a x reverse ∨
      around B a y reverse = around B a x reverse + 1 := by
  cases reverse <;> simp only [around, Bool.false_eq_true, if_false, if_true] at *
  all_goals
    unfold distance at *
    rcases hn with h | h | h | h <;>
      split at low <;> split at high <;> split <;> omega

def primalAdj (F : Formula (CycleCopy V L)) (u v : CycleCopy V L) : Prop :=
  ClauseEdge F u v ∨ ClauseEdge F v u

private theorem cycle_edge_neighbor {u v : CycleCopy V L} {a : V}
    (h : ClauseEdge (groupCycle a) u v) :
    u.1=v.1 ∧ cycleNeighbor (L+1) u.2.val v.2.val := by
  obtain ⟨c,hc,rfl,rfl⟩ := h
  rw [groupCycle,List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨rfl,Or.inl rfl⟩
  · obtain rfl := List.mem_singleton.mp hc
    exact ⟨rfl,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩

private theorem adjacency_cases (ports : List (PortEdge V L)) {u v : CycleCopy V L}
    (h : primalAdj (portCycleFormula ports) u v) :
    (u,v) ∈ ports ∨ (v,u) ∈ ports ∨ (u.1=v.1 ∧ cycleNeighbor (L+1) u.2.val v.2.val) := by
  have forward {x y} (e : ClauseEdge (portCycleFormula ports) x y) :
      (x,y) ∈ ports ∨ (x.1=y.1 ∧ cycleNeighbor (L+1) x.2.val y.2.val) := by
    obtain ⟨c,hc,rfl,rfl⟩ := e
    rw [portCycleFormula,List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
      exact Or.inl hp
    · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hc
      exact Or.inr (cycle_edge_neighbor ⟨c,ha,rfl,rfl⟩)
  rcases h with hf | hr
  · rcases forward hf with hp | hi
    · exact Or.inl hp
    · exact Or.inr (Or.inr hi)
  · rcases forward hr with hp | ⟨hs,hn⟩
    · exact Or.inr (Or.inl hp)
    · refine Or.inr (Or.inr ⟨hs.symm,?_⟩)
      unfold cycleNeighbor at *
      tauto

private theorem is_port (ports : List (PortEdge V L)) {x y : CycleCopy V L}
    (h : (x,y) ∈ ports ∨ (y,x) ∈ ports) : x ∈ endpoints ports := by
  unfold endpoints
  rcases h with h | h
  · exact List.mem_flatMap.mpr ⟨_,h,by simp⟩
  · exact List.mem_flatMap.mpr ⟨_,h,by simp⟩

private theorem matching_unique (ports : List (PortEdge V L)) (hn : (endpoints ports).Nodup)
    {a b c : CycleCopy V L}
    (hb : (a,b) ∈ ports ∨ (b,a) ∈ ports)
    (hc : (a,c) ∈ ports ∨ (c,a) ∈ ports) : b=c := by
  have aux {p q : PortEdge V L} (hp : p ∈ ports) (hq : q ∈ ports)
      (ne : p ≠ q) :
      List.Disjoint [p.1,p.2] [q.1,q.2] := by
    have h := (List.nodup_flatMap.mp hn).2
    exact h.forall (fun {p q} hdis => List.Disjoint.symm hdis) hp hq ne
  have nloop {p : PortEdge V L} (hp : p ∈ ports) : p.1 ≠ p.2 := by
    simpa using (List.nodup_flatMap.mp hn).1 p hp
  rcases hb with hb | hb <;> rcases hc with hc | hc
  · by_contra neq
    exact (aux hb hc (fun eq => neq (congrArg Prod.snd eq))) (a := a) (by simp) (by simp)
  · by_cases eq : (a,b)=(c,a)
    · exact (nloop hb (congrArg Prod.snd eq).symm).elim
    · exact False.elim ((aux hb hc eq) (a := a) (by simp) (by simp))
  · by_cases eq : (b,a)=(a,c)
    · exact (nloop hb (congrArg Prod.fst eq)).elim
    · exact False.elim ((aux hb hc eq) (a := a) (by simp) (by simp))
  · by_contra neq
    exact (aux hb hc (fun eq => neq (congrArg Prod.fst eq))) (a := a) (by simp) (by simp)

/-- Stronger than the cycle-length bound: every nonempty set supporting
two distinct neighbours at each vertex has at least the stated size. -/
theorem small_minimum_degree_two_impossible
    (ports : List (PortEdge V L)) (hn : (endpoints ports).Nodup) (g : Nat)
    (hg : 3 ≤ g) (hB : g+1 ≤ L+1)
    (spacing : ∀ a ∈ endpoints ports, ∀ b ∈ endpoints ports, a.1=b.1 →
        a≠b → g ≤ distance (L+1) a.2.val b.2.val)
    (S : Finset (CycleCopy V L)) (nonempty : S.Nonempty)
    (neighbors : ∀ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, b≠c ∧
      primalAdj (portCycleFormula ports) a b ∧ primalAdj (portCycleFormula ports) a c) :
    g ≤ S.card := by
  classical
  have pick : ∃ a ∈ S, ∀ x ∈ S, x ∈ endpoints ports → a ∈ endpoints ports := by
    by_cases h : ∃ a ∈ S, a ∈ endpoints ports
    · obtain ⟨a,ha,hp⟩ := h
      exact ⟨a,ha,fun _ _ _ => hp⟩
    · obtain ⟨a,ha⟩ := nonempty
      exact ⟨a,ha,fun x hx hp => (h ⟨x,hx,hp⟩).elim⟩
  obtain ⟨a,ha,anchor⟩ := pick
  have internal : ∃ x ∈ S, a.1=x.1 ∧ cycleNeighbor (L+1) a.2.val x.2.val := by
    obtain ⟨b,hb,c,hc,ne,ab,ac⟩ := neighbors a ha
    rcases adjacency_cases ports ab with p | p | step
    · rcases adjacency_cases ports ac with q | q | step
      · exact (ne (matching_unique ports hn (.inl p) (.inl q))).elim
      · exact (ne (matching_unique ports hn (.inl p) (.inr q))).elim
      · exact ⟨c,hc,step⟩
    · rcases adjacency_cases ports ac with q | q | step
      · exact (ne (matching_unique ports hn (.inr p) (.inl q))).elim
      · exact (ne (matching_unique ports hn (.inr p) (.inr q))).elim
      · exact ⟨c,hc,step⟩
    · exact ⟨b,hb,step⟩
  obtain ⟨x,hx,group,step⟩ := internal
  obtain ⟨reverse,first⟩ := neighbor_at_anchor (by omega) step
  let pos (v : CycleCopy V L) := around (L+1) a.2.val v.2.val reverse
  have covers (k : Nat) (hk : k < g) : ∃ v ∈ S, a.1=v.1 ∧ pos v=k := by
    induction k with
    | zero => exact ⟨a,ha,rfl,by cases reverse <;> simp [pos,around,distance]⟩
    | succ k ih =>
      by_cases kz : k=0
      · subst k
        exact ⟨x,hx,group,first⟩
      obtain ⟨v,hv,vg,hvk⟩ := ih (by omega)
      have notPort : v ∉ endpoints ports := by
        intro hport
        have ap := anchor v hv hport
        have av : a≠v := by
          intro h
          subst v
          have : pos a=0 := by cases reverse <;> simp [pos,around,distance]
          omega
        have p := spacing a ap v hport vg av
        have q := spacing v hport a ap vg.symm (Ne.symm av)
        cases reverse <;> simp [pos,around] at hvk <;> omega
      obtain ⟨b,hb,c,hc,ne,vb,vc⟩ := neighbors v hv
      have inside {z} (adj : primalAdj (portCycleFormula ports) v z) :
          v.1=z.1 ∧ cycleNeighbor (L+1) v.2.val z.2.val := by
        rcases adjacency_cases ports adj with p | p | p
        · exact (notPort (is_port ports (.inl p))).elim
        · exact (notPort (is_port ports (.inr p))).elim
        · exact p
      obtain ⟨gb,nb⟩ := inside vb
      obtain ⟨gc,nc⟩ := inside vc
      have next {z : CycleCopy V L} (hz : cycleNeighbor (L+1) v.2.val z.2.val) :
          pos z+1=k ∨ pos z=k+1 := by
        have lo : 0 < pos v := by omega
        have hi : pos v+1 < L+1 := by omega
        have hn : pos z + 1 = pos v ∨ pos z = pos v + 1 :=
          around_neighbor a.2.isLt v.2.isLt z.2.isLt reverse lo hi hz
        simpa only [hvk] using hn
      rcases next nb with pb | pb
      · rcases next nc with pc | pc
        · have equalPos : pos b=pos c := by omega
          have equalIndex := around_injective a.2.isLt reverse b.2.isLt c.2.isLt equalPos
          exact (ne (Sigma.ext (gb.symm.trans gc) (heq_of_eq (Fin.ext equalIndex)))).elim
        · exact ⟨c,hc,vg.trans gc,pc⟩
      · exact ⟨b,hb,vg.trans gb,pb⟩
  have hsubset : Finset.Iio g ⊆ S.image pos := by
    intro k hk
    obtain ⟨v,hv,_,hp⟩ := covers k (Finset.mem_Iio.mp hk)
    exact Finset.mem_image.mpr ⟨v,hv,hp⟩
  simpa using (Finset.card_le_card hsubset).trans Finset.card_image_le

#print axioms small_minimum_degree_two_impossible
end WidthPaper.SignedLift

