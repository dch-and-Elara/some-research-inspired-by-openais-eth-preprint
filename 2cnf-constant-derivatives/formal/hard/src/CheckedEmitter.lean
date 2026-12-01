import FunctionalEmitter

namespace WidthPaper.Emitter

def occurrences (x : PathInstance) (v : Fin x.n) : List (Fin x.bags.length) :=
  (List.finRange x.bags.length).filter (fun i => decide (v ∈ x.bags.get i))

def checkVertex (x : PathInstance) (v : Fin x.n) : Bool :=
  match occurrences x v with
  | [] => false
  | first :: rest =>
    let last := rest.getLastD first
    decide (first ≤ last) &&
      (List.finRange x.bags.length).all (fun i =>
        decide (v ∈ x.bags.get i) == decide (first ≤ i ∧ i ≤ last))

def checkEdge (x : PathInstance) (e : Literal x.n × Literal x.n) : Bool :=
  x.bags.any (fun b => decide (e.1.index ∈ b ∧ e.2.index ∈ b))

def checkPath (x : PathInstance) : Bool :=
  (List.finRange x.n).all (checkVertex x) && x.clauses.all (checkEdge x)

theorem checkVertex_span {x : PathInstance} {v : Fin x.n} (h : checkVertex x v = true) :
    ∃ lo hi : Fin x.bags.length, lo ≤ hi ∧
      ∀ i, v ∈ x.bags.get i ↔ lo ≤ i ∧ i ≤ hi := by
  unfold checkVertex at h
  split at h
  · contradiction
  · rename_i lo rest he
    rw [Bool.and_eq_true] at h
    obtain ⟨horder,hitems⟩ := h
    refine ⟨lo,rest.getLastD lo,of_decide_eq_true horder,?_⟩
    intro i
    have hi := List.all_eq_true.mp hitems i (by simp)
    simpa only [beq_iff_eq, decide_eq_decide] using hi

/-- The executable interval check inspects the supplied bags themselves.
Soundness is uniform over the number of vertices, clauses and bags. -/
theorem checkPath_sound {x : PathInstance} (h : checkPath x = true) : x.ValidPath := by
  rw [checkPath, Bool.and_eq_true] at h
  obtain ⟨vertices,edges⟩ := h
  have spans (v : Fin x.n) := checkVertex_span (List.all_eq_true.mp vertices v (by simp))
  constructor
  · intro v
    obtain ⟨lo,hi,hord,hm⟩ := spans v
    exact ⟨lo,(hm lo).mpr ⟨le_rfl,hord⟩⟩
  constructor
  · intro e he
    have hcheck := List.all_eq_true.mp edges e he
    obtain ⟨b,hb,he'⟩ := List.any_eq_true.mp hcheck
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    exact ⟨i,of_decide_eq_true he'⟩
  · intro v i j k hij hjk hi hk
    obtain ⟨lo,hi',_,hm⟩ := spans v
    exact (hm j).mpr ⟨((hm i).mp hi).1.trans hij,hjk.trans ((hm k).mp hk).2⟩

def parityColour (i : Fin n) : Bool := i.val % 2 == 1

def checkSigned (x : PathInstance) : Bool :=
  (List.finRange x.n).all (fun i => decide (x.incidence i ≤ 3)) &&
    x.clauses.all (fun e => parityColour e.1.index != parityColour e.2.index)

def checkPositive (x : PathInstance) : Bool :=
  x.clauses.all (fun e => e.1.sign && e.2.sign && (e.1.index != e.2.index))

theorem checkSigned_sound {x : PathInstance} (h : checkSigned x = true) :
    x.ReadAtMost 3 ∧ x.UnitFree ∧ x.Bipartite := by
  rw [checkSigned, Bool.and_eq_true] at h
  obtain ⟨hi,hc⟩ := h
  have hc' (e : Literal x.n × Literal x.n) (he : e ∈ x.clauses) :
      parityColour e.1.index ≠ parityColour e.2.index := by
    simpa using List.all_eq_true.mp hc e he
  exact ⟨fun i => of_decide_eq_true (List.all_eq_true.mp hi i (by simp)),
    fun e he eq => hc' e he (congrArg parityColour eq), ⟨parityColour,hc'⟩⟩

theorem checkPositive_sound {x : PathInstance} (h : checkPositive x = true) :
    x.Positive ∧ x.UnitFree := by
  have hw (e : Literal x.n × Literal x.n) (he : e ∈ x.clauses) :
      (e.1.sign = true ∧ e.2.sign = true) ∧ e.1.index ≠ e.2.index := by
    simpa using List.all_eq_true.mp h e he
  exact ⟨fun e he => (hw e he).1,fun e he => (hw e he).2⟩

def checkedEmitter (s : SAT3) (zero signed : Bool) : Option PathInstance := do
  let x ← emitFunctional s zero signed
  if checkPath x && (if signed then checkSigned x else checkPositive x) then some x else none

/-- This is an output soundness check, not a totality theorem for the producer. -/
theorem checkedEmitter_sound {s : SAT3} {zero signed : Bool} {x : PathInstance}
    (h : checkedEmitter s zero signed = some x) :
    x.ValidPath ∧ x.UnitFree ∧ (if signed then x.ReadAtMost 3 ∧ x.Bipartite else x.Positive) := by
  cases signed with
  | false =>
    cases he : emitFunctional s zero false with
    | none => simp [checkedEmitter,he] at h
    | some y =>
      simp [checkedEmitter,he] at h
      rcases h with ⟨⟨hpath,hshape⟩,rfl⟩
      exact ⟨checkPath_sound hpath,(checkPositive_sound hshape).2,(checkPositive_sound hshape).1⟩
  | true =>
    cases he : emitFunctional s zero true with
    | none => simp [checkedEmitter,he] at h
    | some y =>
      simp [checkedEmitter,he] at h
      rcases h with ⟨⟨hpath,hshape⟩,rfl⟩
      obtain ⟨hr,hu,hb⟩ := checkSigned_sound hshape
      exact ⟨checkPath_sound hpath,hu,hr,hb⟩

theorem checkedEmitter_encode {s : SAT3} {zero signed : Bool} {x : PathInstance}
    (h : checkedEmitter s zero signed = some x) :
    x.ValidPath ∧ ∃ t ≤ 6*x.word.length+2, (Program.primitive serializer).Runs (pathWire x) t x.word :=
  ⟨(checkedEmitter_sound h).1,path_serializer x⟩

end WidthPaper.Emitter
