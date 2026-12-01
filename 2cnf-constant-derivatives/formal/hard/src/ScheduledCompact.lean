import ScheduledSigned
import CompactWalk

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CopyParity CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift

variable {N T : Nat} {old : List (Fin N × Fin N)}
variable (g : Nat) (nonempty : old ≠ []) (H : OldHosts old T)

local notation "L0" => (cycleLast g old)
local notation "Lfit" => (fixed_block g nonempty)
local notation "Stride" => (fixedStride_min g)
local notation "Fit" => (degree_le_max old)
local notation "Ports" => (routes old Stride Fit Lfit)
local notation "Timed" => (timedWalk Stride Fit Lfit H)
local notation "Edge" => (edgeTick (L:=L0) (s:=fixedStride g) (Δ:=maxDegree old) H)
local notation "W" => (compactWalk Timed Edge)
local notation "Horizon" => ((eventTimes Timed Edge).card)
local notation "EventCap" => (N*(L0+1)+N+old.length)
local notation "Active" t => (oldActive H (oldBagIndex (eventAt Timed Edge t)))

private theorem portsCompact :
    ∀ p ∈ Ports, ∃ t, Alive W t p.1 ∧ Alive W t p.2 := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨clip Timed Edge (Edge i) (edge_mem Timed Edge i),
    covered_compact_edge Timed Edge i _ (port_alive_at_edge Stride Fit Lfit H i false),
    covered_compact_edge Timed Edge i _ (port_alive_at_edge Stride Fit Lfit H i true)⟩

private theorem compactLive (t : Fin Horizon) (v : Fin N)
    (lo : (W).enter v 0 ≤ t) (hi : t ≤ (W).close v) : v ∈ Active t := by
  have a := (anchor_live W v t).mpr ⟨lo,hi⟩
  have b := (compact_alive Timed Edge t _).mp a
  have c := (anchor_live Timed v (eventAt Timed Edge t)).mp b
  exact timedWalk_live Stride Fit Lfit H _ v c.1 c.2

noncomputable def signedCompactPath (K : Nat) (zero : Bool) : PathInstance :=
  path (numbering N L0) Ports W K zero

private theorem compact_bag_fields {A : Type} (bags : List (List A)) (q : Nat)
    (bound : ∀ b ∈ bags, b.length ≤ q) :
    (bags.map fun b => (1+b.length)).sum ≤ bags.length*(1+q) := by
  induction bags with
  | nil => simp
  | cons b tail ih =>
    have h := bound b (by simp)
    have t := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The same numbered formula, same compact event walk, target-dependent budget,
and same field stream consumed by the bit-level serializer. -/
theorem signedCompactPath_exact (hg : 3 ≤ g) (K q : Nat) (zero : Bool)
    (width : ∀ t, (oldActive H t).card ≤ q) :
    let x := signedCompactPath g nonempty H K zero
    let B := L0+1
    let U := x.n+x.budget+x.clauses.length+x.bags.length+2*q+1
    let bound := (4+4*(old.length+N*B)+EventCap*(2*q+2))*(2*(Nat.log 2 U+1)+1)
    x.ValidPath ∧ x.UnitFree ∧ x.Bipartite ∧ x.width ≤ 2*q ∧
    (∀ v : CycleCopy (Fin N) L0, (polarity false (portCycleFormula Ports)).count v=1 ∧
      (polarity true (portCycleFormula Ports)).count v≤2) ∧
    HasGirthAtLeast (portCycleFormula Ports) g ∧
    x.budget = (if zero then B*K else N*B-N+K) ∧ x.n=N*B ∧
    x.clauses.length=old.length+N*B ∧ x.bags.length≤EventCap ∧
    (x.yes (if zero then 0 else 1) ↔
      FormulaYes (old.map (fun (u,v) => positiveClause u v)) K (if zero then 0 else 1)) ∧
    x.word.length ≤ bound ∧
    (∃ steps ≤ 6*bound+2,
      (Program.primitive Emitter.serializer).Runs (Emitter.pathWire x) steps x.word) := by
  let x := signedCompactPath g nonempty H K zero
  let B := L0+1
  let U := x.n+x.budget+x.clauses.length+x.bags.length+2*q+1
  let bound := (4+4*(old.length+N*B)+EventCap*(2*q+2))*(2*(Nat.log 2 U+1)+1)
  have hs : g+1 ≤ fixedStride g := by unfold fixedStride; omega
  have hb : g+1 ≤ B := by
    change g+1 ≤ cycleLast g old+1
    rw [fixed_block g nonempty]
    unfold block
    exact hs.trans (Nat.le_mul_of_pos_right _ (maxDegree_pos nonempty))
  have he : fixedStride g%2=0 := by simp [fixedStride]
  obtain ⟨valid,unit,bip,width',counts,girth,budget,clauses,bags,sem,run⟩ :=
    routed_path_and_cost old nonempty Stride Fit Lfit he g hg hs hb (numbering N L0) W K q zero
      (portsCompact g nonempty H)
      (fun t => Active t)
      (compactLive g nonempty H) (fun t => width (oldBagIndex (eventAt Timed Edge t)))
  have bagCaps : ∀ b ∈ x.bags, b.length ≤ 2*q+1 :=
    walk_bag_sizes (numbering N L0) (portCycleFormula Ports) W x.budget q (fun t => Active t)
      (compactLive g nonempty H) (fun t => width (oldBagIndex (eventAt Timed Edge t)))
  have hsum := compact_bag_fields x.bags (2*q+1) bagCaps
  have bagEq : x.bags.length = Horizon := bags
  have clauseEq : x.clauses.length = old.length+N*B := by simpa using clauses
  rw [bagEq] at hsum
  have countBound : Horizon ≤ EventCap := by
    simpa only [Fintype.card_fin] using event_bound Timed Edge
  have hsum' := hsum.trans (Nat.mul_le_mul_right (1+(2*q+1)) countBound)
  have hmass : Emitter.pathMass x ≤ 4+4*(old.length+N*B)+EventCap*(2*q+2) := by
    unfold Emitter.pathMass
    rw [clauseEq]
    simpa only [Nat.add_comm 1, Nat.add_assoc] using
      (Nat.add_le_add_left hsum' (4+4*(old.length+N*B)))
  have hbits : x.word.length ≤ bound := by
    have hu : x.n ≤ U ∧ x.budget ≤ U ∧ x.clauses.length ≤ U ∧ x.bags.length ≤ U ∧ 2*q+1 ≤ U := by
      dsimp [U]
      omega
    exact (Emitter.path_word_length x U hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1
      (fun b hb => (bagCaps b hb).trans hu.2.2.2.2)).trans (Nat.mul_le_mul_right _ hmass)
  obtain ⟨steps, fits, actual⟩ := run
  refine ⟨valid,unit,bip,width',counts,girth,?_,rfl,clauseEq,bagEq.le.trans countBound,sem,hbits,
    ⟨steps, fits.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hbits) 2),actual⟩⟩
  simpa using budget

#print axioms signedCompactPath
#print axioms signedCompactPath_exact
end WidthPaper.SignedLift

