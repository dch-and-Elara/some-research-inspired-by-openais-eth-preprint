import BinarySAT

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

/-- Accept only the literal binary language used by SAT3Language. -/
def readCanonical (w : Word) : Option SAT3 := do
  let (s,rest) ← readSAT3 w
  if rest.isEmpty && (s.word == w) then some s else none

theorem parsed_noncanonical :
    ∃ s : SAT3, readSAT3 [false,false] = some (s,[]) ∧ s.yes ∧
      ¬ SAT3Language [false,false] := by
  let s : SAT3 := ⟨0,[],by simp⟩
  refine ⟨s,rfl,⟨fun _ => false,by simp [s]⟩,?_⟩
  rintro ⟨t,h,_⟩
  have he := readSAT3_encoded t []
  simp only [List.append_nil,h] at he
  have ht : t = s := by
    have hs : readSAT3 [false,false] = some (s,[]) := rfl
    rw [hs] at he
    exact congrArg Prod.fst (Option.some.inj he).symm
  subst t
  exact (by decide : s.word ≠ [false,false]) h

theorem readCanonical_sound {w : Word} {s : SAT3} (h : readCanonical w = some s) :
    s.word = w := by
  unfold readCanonical at h
  cases hp : readSAT3 w with
  | none => simp [hp] at h
  | some data =>
    obtain ⟨t,r⟩ := data
    cases r <;> simp [hp] at h
    exact h.2 ▸ h.1

theorem readCanonical_encoded (s : SAT3) : readCanonical s.word = some s := by
  have h : readSAT3 s.word = some (s,[]) := by simpa using readSAT3_encoded s []
  simp [readCanonical,h]

theorem readCanonical_language (w : Word) :
    (∃ s : SAT3, readCanonical w = some s ∧ s.yes) ↔ SAT3Language w := by
  constructor
  · rintro ⟨s,hs,hy⟩
    exact ⟨s,readCanonical_sound hs,hy⟩
  · rintro ⟨s,rfl,hy⟩
    exact ⟨s,readCanonical_encoded s,hy⟩

#print axioms parsed_noncanonical
#print axioms readCanonical_language

end WidthPaper.ReductionComplete

