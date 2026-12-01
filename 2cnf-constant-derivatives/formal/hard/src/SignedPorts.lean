import PortProperties

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

open CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift

variable {V : Type} [DecidableEq V]

/-- The list is in host order. Each oriented edge produces a zero-side and a
one-side visit. The implementation derives ranks from the earlier visits. -/
def visits (old : List (V × V)) : List (V × Bool) :=
  old.flatMap fun (u,v) => [(u,false),(v,true)]

def rank (xs : List (V × Bool)) (i : Nat) (v : V) : Nat :=
  (xs.take i).countP (fun x => decide (x.1 = v))

def degree (old : List (V × V)) (v : V) : Nat :=
  (visits old).countP (fun x => decide (x.1 = v))

def block (s Δ : Nat) : Nat := s*Δ

def rankAt (old : List (V × V)) (i : Fin old.length) (side : Bool) : Nat :=
  let edge := old[i]
  rank (visits old) (2*i.val+side.toNat) (if side then edge.2 else edge.1)

private theorem length_visits (old : List (V × V)) :
    (visits old).length = 2 * old.length := by
  induction old with
  | nil => rfl
  | cons e tail ih => simp [visits]; omega

private theorem visit_at (old : List (V × V)) (i : Fin old.length) (side : Bool) :
    (visits old)[2*i.val+side.toNat]'(by rw [length_visits]; cases side <;> simp <;> omega) =
      (if side then old[i].2 else old[i].1, side) := by
  induction old with
  | nil => exact Fin.elim0 i
  | cons e tail ih =>
    rcases i with ⟨_ | j, hj⟩
    · cases side <;> rfl
    · have h : j < tail.length := by simpa using hj
      cases side
      · have idx : 2*(j+1)+false.toNat = (2*j)+1+1 := by simp; omega
        simp only [visits, List.flatMap_cons, List.cons_append, List.nil_append, idx,
          List.getElem_cons_succ, Bool.false_eq_true, if_false] at *
        exact ih ⟨j,h⟩
      · have idx : 2*(j+1)+true.toNat = (2*j+1)+1+1 := by simp; omega
        simp only [visits, List.flatMap_cons, List.cons_append, List.nil_append, idx,
          List.getElem_cons_succ, if_true] at *
        exact ih ⟨j,h⟩

private theorem rank_monotone (xs : List (V × Bool)) (v : V) :
    Monotone (fun i => rank xs i v) := by
  intro i j hij
  unfold rank
  exact List.Sublist.countP_le (List.take_sublist_take_left hij)

private theorem rank_step (xs : List (V × Bool)) (i : Nat) (v : V)
    (hi : i < xs.length) (hit : xs[i].1 = v) :
    rank xs (i+1) v = rank xs i v + 1 := by
  unfold rank
  rw [List.take_succ_eq_append_getElem (by exact hi), List.countP_append]
  simp [hit]

theorem rankAt_lt_degree (old : List (V × V)) (i : Fin old.length) (side : Bool) :
    rankAt old i side < degree old (if side then old[i].2 else old[i].1) := by
  let p := 2*i.val+side.toNat
  let v := if side then old[i].2 else old[i].1
  have hp : p < (visits old).length := by rw [length_visits]; dsimp [p]; cases side <;> simp <;> omega
  have hit : (visits old)[p].1 = v := congrArg Prod.fst (visit_at old i side)
  have h := rank_step (visits old) p v hp hit
  have hm := rank_monotone (visits old) v (show p+1 ≤ (visits old).length by omega)
  change rank (visits old) (p+1) v ≤ rank (visits old) (visits old).length v at hm
  simpa [rankAt, degree, rank, p, v] using (show rank (visits old) p v < rank (visits old) (visits old).length v by omega)

variable (old : List (V × V)) {s Δ L : Nat}
variable (stride : 2 ≤ s) (fits : ∀ v, degree old v ≤ Δ) (size : L+1 = block s Δ)

def route (i : Fin old.length) (side : Bool) : CycleCopy V L :=
  ⟨if side then old[i].2 else old[i].1,
   ⟨s*rankAt old i side + side.toNat, by
    rw [size]
    exact port_position_valid stride (by cases side <;> decide)
      ((rankAt_lt_degree old i side).trans_le (fits _))⟩⟩

def routes : List (PortEdge V L) :=
  List.ofFn fun i : Fin old.length => (route old stride fits size i false, route old stride fits size i true)

theorem route_parity (evenStride : s % 2 = 0) (i : Fin old.length) (side : Bool) :
    (route old stride fits size i side).2.val % 2 = side.toNat := by
  cases side <;> simp [route, Nat.add_mod, Nat.mul_mod, evenStride]

theorem originalClauses_routes :
    originalClauses (routes old stride fits size) = old.map (fun (u,v) => positiveClause u v) := by
  apply List.ext_getElem
  · simp [originalClauses, routes]
  · intro i h₁ h₂
    simp [originalClauses, routes, route]

theorem distinct_ranks_in_visit_order
    (i j : Fin old.length) (a b : Bool)
    (earlier : 2*i.val+a.toNat < 2*j.val+b.toNat)
    (same : (route old stride fits size i a).1 = (route old stride fits size j b).1) :
    rankAt old i a < rankAt old j b := by
  let p := 2*i.val+a.toNat
  let q := 2*j.val+b.toNat
  let v := (route old stride fits size i a).1
  have hp : p < (visits old).length := by rw [length_visits]; dsimp [p]; cases a <;> simp <;> omega
  have hit : (visits old)[p].1 = v := congrArg Prod.fst (visit_at old i a)
  have hstep := rank_step (visits old) p v hp hit
  have mono := rank_monotone (visits old) v (show p+1 ≤ q by exact earlier)
  change rank (visits old) (p+1) v ≤ rank (visits old) q v at mono
  change rank (visits old) p v < rank (visits old) q (route old stride fits size j b).1
  rw [← same]
  change rank (visits old) p v < rank (visits old) q v
  omega

private theorem smaller_port_gap {j k ε δ : Nat}
    (hj : j < k) (hε : ε ≤ 1) :
    s-1 ≤ (s*k+δ)-(s*j+ε) := by
  have hmul := Nat.mul_le_mul_left s (show j+1 ≤ k by omega)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem ordered_gap (i j : Fin old.length) (a b : Bool)
    (earlier : 2*i.val+a.toNat < 2*j.val+b.toNat)
    (same : (route old stride fits size i a).1 = (route old stride fits size j b).1) :
    s-1 ≤ (route old stride fits size j b).2.val-(route old stride fits size i a).2.val :=
  smaller_port_gap (distinct_ranks_in_visit_order old stride fits size i j a b earlier same)
    (by cases a <;> decide)

private theorem wrap_gap (i j : Fin old.length) (a b : Bool) :
    s-1 ≤ (L+1)-(route old stride fits size i a).2.val+(route old stride fits size j b).2.val := by
  have hj := (rankAt_lt_degree old i a).trans_le (fits _)
  have hmul := Nat.mul_le_mul_left s (show rankAt old i a+1 ≤ Δ by omega)
  rw [Nat.mul_add,Nat.mul_one] at hmul
  have ha : a.toNat ≤ 1 := by cases a <;> decide
  change s-1 ≤ (L+1)-(s*rankAt old i a+a.toNat)+(s*rankAt old j b+b.toNat)
  rw [size, block]
  omega

theorem route_gap (i j : Fin old.length) (a b : Bool)
    (same : (route old stride fits size i a).1 = (route old stride fits size j b).1)
    (ne : (i,a) ≠ (j,b)) :
    let x := (route old stride fits size i a).2.val
    let y := (route old stride fits size j b).2.val
    s-1 ≤ y-x ∨ s-1 ≤ (L+1)-x+y := by
  have different : 2*i.val+a.toNat ≠ 2*j.val+b.toNat := by
    intro h
    have ij : i=j := Fin.ext (by cases a <;> cases b <;> simp at h <;> omega)
    subst j
    have ab : a=b := by cases a <;> cases b <;> simp_all
    exact ne (by rw [ab])
  rcases lt_or_gt_of_ne different with lt | gt
  · exact Or.inl (ordered_gap old stride fits size i j a b lt same)
  · exact Or.inr (wrap_gap old stride fits size i j a b)

private theorem earlier_position (i j : Fin old.length) (a b : Bool)
    (earlier : 2*i.val+a.toNat < 2*j.val+b.toNat)
    (same : (route old stride fits size i a).1 = (route old stride fits size j b).1) :
    (route old stride fits size i a).2.val < (route old stride fits size j b).2.val := by
  have gap := ordered_gap old stride fits size i j a b earlier same
  omega

theorem route_injective : Function.Injective (fun p : Fin old.length × Bool =>
    route old stride fits size p.1 p.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have values := congrArg (fun x : CycleCopy V L => x.2.val) eq
  have same := congrArg Sigma.fst eq
  rcases lt_trichotomy (2*i.val+a.toNat) (2*j.val+b.toNat) with lt | he | gt
  · exact (Nat.ne_of_lt (earlier_position old stride fits size i j a b lt same) values).elim
  · have ij : i=j := Fin.ext (by cases a <;> cases b <;> simp at he <;> omega)
    subst j
    have ab : a=b := by cases a <;> cases b <;> simp_all
    simp [ab]
  · exact (Nat.ne_of_lt (earlier_position old stride fits size j i b a gt same.symm) values.symm).elim

theorem endpoints_nodup : (endpoints (routes old stride fits size)).Nodup := by
  have distinct : ((List.finRange old.length).flatMap
      (fun i => [(i,false),(i,true)])).Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · simp
    · apply (List.nodup_finRange old.length).imp
      intro i j h x hx hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with hy | hy <;>
        exact h (congrArg Prod.fst hy)
  have hmap := distinct.map (route_injective old stride fits size)
  simpa [endpoints,routes,List.map_flatMap,List.flatMap_map,List.ofFn_eq_map,Function.comp_def] using hmap

theorem routing_spacing (i j : Fin old.length) (a b : Bool)
    (same : (route old stride fits size i a).1 = (route old stride fits size j b).1)
    (ne : (i,a) ≠ (j,b))
    (sorted : (route old stride fits size i a).2.val ≤ (route old stride fits size j b).2.val) :
    s-1 ≤ (route old stride fits size j b).2.val-(route old stride fits size i a).2.val := by
  have earlier : 2*i.val+a.toNat < 2*j.val+b.toNat := by
    rcases lt_trichotomy (2*i.val+a.toNat) (2*j.val+b.toNat) with lt | eq | gt
    · exact lt
    · have ij : i=j := Fin.ext (by cases a <;> cases b <;> simp at eq <;> omega)
      subst j
      have ab : a=b := by cases a <;> cases b <;> simp_all
      exact (ne (by rw [ab])).elim
    · have := earlier_position old stride fits size j i b a gt same.symm
      omega
  exact ordered_gap old stride fits size i j a b earlier same

theorem routing_wrap (i j : Fin old.length) (a b : Bool) :
    s-1 ≤ (L+1)-(route old stride fits size i a).2.val+(route old stride fits size j b).2.val :=
  wrap_gap old stride fits size i j a b

#print axioms endpoints_nodup
#print axioms routing_spacing
#print axioms routing_wrap
#print axioms rankAt_lt_degree
#print axioms route
#print axioms route_parity
#print axioms originalClauses_routes

end WidthPaper.SignedLift


