import EasyReader
import TriangleLayout
import Mathlib.Data.Fintype.Card

namespace WidthPaper.Emitter

private def posEdge (i j : Fin n) : Literal n × Literal n :=
  (⟨i,true⟩, ⟨j,true⟩)

/-- Exact positive fixed outputs of the reference emitter.
The signed reduction applies its lift to these positive instances. -/
def fixedInstance (zero accept : Bool) : PathInstance :=
  if zero then
    ⟨4, [posEdge 0 1, posEdge 1 2, posEdge 2 3], if accept then 4 else 1,
      [[0],[0,1],[1,2],[2,3]]⟩
  else
    ⟨2, [posEdge 0 1], if accept then 2 else 1, [[0,1]]⟩

private def litPair (n : Nat) : Literal n ≃ Fin n × Bool where
  toFun l := (l.index,l.sign)
  invFun p := ⟨p.1,p.2⟩
  left_inv := by rintro ⟨_,_⟩; rfl
  right_inv := by rintro ⟨_,_⟩; rfl

instance literalFinite (n : Nat) : Fintype (Literal n) :=
  Fintype.ofEquiv (Fin n × Bool) (litPair n).symm

theorem fixed_path (zero accept : Bool) : (fixedInstance zero accept).ValidPath := by
  let short : Fin 2 → ClosedSpan 1 := fun _ => ⟨0,0,le_rfl⟩
  let long : Fin 4 → ClosedSpan 4 := fun v =>
    ⟨v, ⟨min (v.val+1) 3, by omega⟩, by have := v.isLt; change v.val ≤ min (v.val+1) 3; omega⟩
  cases zero
  · change (spanInstance short [posEdge 0 1] _).ValidPath
    apply span_valid
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨0, ⟨le_rfl,le_rfl⟩, ⟨le_rfl,le_rfl⟩⟩
  · change (spanInstance long [posEdge 0 1,posEdge 1 2,posEdge 2 3] _).ValidPath
    apply span_valid
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨1, ⟨by decide,by decide⟩, ⟨by decide,by decide⟩⟩
    · exact ⟨2, ⟨by decide,by decide⟩, ⟨by decide,by decide⟩⟩
    · exact ⟨3, ⟨by decide,by decide⟩, ⟨by decide,by decide⟩⟩

theorem fixed_structure (zero accept : Bool) :
    let x := fixedInstance zero accept
    x.Positive ∧ x.UnitFree ∧ x.ReadAtMost 3 ∧ x.Bipartite ∧ x.width ≤ 1 := by
  cases zero <;> cases accept <;>
    simp only <;> refine ⟨?_,?_,?_,⟨fun i => i.val % 2 == 0,?_⟩,?_⟩ <;>
    simp [PathInstance.Positive, PathInstance.UnitFree, PathInstance.ReadAtMost, fixedInstance, posEdge] <;>
    decide

/-- One finite controller writes one of two closed words. Its only
nontrivial stack action after dispatch is the push of a single output bit. -/
def fixedWriter (yes no : Word) : Machine where
  work := 0
  states := 1 + (yes.length+1) + (no.length+1)
  start := ⟨0, by omega⟩
  action q top :=
    if q.val = 0 then
      match top 0 with
      | some true => some (⟨1, by omega⟩, fun _ => .keep)
      | some false => some (⟨yes.length+2, by omega⟩, fun _ => .keep)
      | none => none
    else
      let nextBit :=
        if q.val ≤ yes.length+1 then yes.reverse[q.val-1]?
        else no.reverse[q.val-(yes.length+2)]?
      match nextBit with
      | none => none
      | some b =>
        if h : q.val+1 < 1 + (yes.length+1) + (no.length+1) then
          some (⟨q.val+1,h⟩, fun i => if i.val = 1 then .push b else .keep)
        else none

def easyWriter (zero : Bool) : Machine :=
  fixedWriter (fixedInstance zero true).word (fixedInstance zero false).word

set_option maxRecDepth 8192 in
theorem easy_writer_run (zero accept : Bool) :
    ∃ t ≤ 192,
      (Program.primitive (easyWriter zero)).Runs [accept] t (fixedInstance zero accept).word := by
  cases zero <;> cases accept <;> exact evalMachine_output (fuel := 192) (by rfl)

def easyEmitter (zero : Bool) : Program :=
  .then (.primitive easyReader) (.primitive (easyWriter zero))

set_option maxRecDepth 8192 in
theorem easy_word_bound (zero accept : Bool) : (fixedInstance zero accept).word.length ≤ 191 := by
  cases zero <;> cases accept <;> decide

/-- All inputs with at most one source clause pass through the real binary
path. The linear bound is uniform in the number and magnitudes of declared IDs. -/
theorem easy_emitter (zero : Bool) (s : SAT3) (hs : s.clauses.length ≤ 1) :
    let x := fixedInstance zero (easyAnswer s.clauses)
    x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧ x.ReadAtMost 3 ∧ x.Bipartite ∧ x.width ≤ 1 ∧
    x.word.length ≤ 191 ∧
    ∃ t ≤ s.word.length+205, (easyEmitter zero).Runs s.word t x.word := by
  dsimp only
  obtain ⟨a,ha,hread⟩ := easy_reader_run s hs
  obtain ⟨b,hb,hwrite⟩ := easy_writer_run zero (easyAnswer s.clauses)
  obtain ⟨hp,hu,hr,hbip,hw⟩ := fixed_structure zero (easyAnswer s.clauses)
  refine ⟨fixed_path _ _, hp,hu,hr,hbip,hw,easy_word_bound _ _, ?_⟩
  exact ⟨a+1+b, by omega, .then hread hwrite⟩

end WidthPaper.Emitter
