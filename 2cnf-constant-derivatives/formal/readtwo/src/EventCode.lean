import ReadTwoStackPriceColumns

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false

/-- Every legal code denotes one of the three introduce operations, three
forget operations, or 256 truth tables. The field uses unary only for
this fixed, bounded alphabet. -/
abbrev EventCode := Fin 262

def decodeEvent (code : EventCode) : Event :=
  if h : code.val < 3 then .introduce ⟨code.val,h⟩
  else if h : code.val < 6 then .forget ⟨code.val-3,by omega⟩
  else .clause (StackKey.tableAt ⟨code.val-6,by have := code.isLt; omega⟩)

theorem decodeEvent_surjective : Function.Surjective decodeEvent := by
  intro e
  cases e with
  | introduce j =>
    refine ⟨⟨j.val,by have := j.isLt; omega⟩,?_⟩
    simp [decodeEvent,j.isLt]
  | forget j =>
    refine ⟨⟨j.val+3,by have := j.isLt; omega⟩,?_⟩
    have h₀ : ¬j.val+3 < 3 := by omega
    have h₁ : j.val+3 < 6 := by have := j.isLt; omega
    simp [decodeEvent,h₀,h₁]
  | clause f =>
    obtain ⟨j,rfl⟩ := StackKey.tableAt_surjective f
    refine ⟨⟨j.val+6,by have := j.isLt; omega⟩,?_⟩
    have h₀ : ¬j.val+6 < 3 := by omega
    have h₁ : ¬j.val+6 < 6 := by omega
    simp [decodeEvent,h₀,h₁]

def codeWord (e : EventCode) : Word := List.replicate e.val true ++ [false]

def eventWord (es : List EventCode) : Word := es.flatMap codeWord

theorem eventWord_length (es : List EventCode) : (eventWord es).length ≤ 262*es.length := by
  induction es with
  | nil => simp [eventWord]
  | cons h t ih =>
    have hs := h.isLt
    simp only [eventWord,List.flatMap_cons,List.length_append,codeWord,List.length_replicate,
      List.length_cons,List.length_nil] at *
    omega

#print axioms decodeEvent_surjective
#print axioms eventWord_length

end WidthPaper.ReadTwo.Complete
