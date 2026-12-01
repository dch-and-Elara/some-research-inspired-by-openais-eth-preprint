import ReductionHeaders
import ReductionTotalSpec
import ReadTwoCanonicalDigits

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.FrameLoad

open FinalHard.Blocks
open ReadTwo

theorem digits_compat (ds : Word) : canonicalDigits ds = StackCanonical.canonical ds := by
  rcases ds with _ | ⟨b,ds⟩
  · rfl
  · cases b <;> cases ds <;> rfl

private theorem checked_natWord (n : Nat) (tail : Word) :
    checkedNumeral (natWord n ++ tail) = some (StackHeader.payload n,tail) := by
  have h : natWord n ++ tail = List.replicate (StackHeader.payload n).length true ++
      false :: (StackHeader.payload n ++ tail) := by
    simp [natWord,StackHeader.payload,List.append_assoc]
  rw [h,checked_frame,digits_compat,StackCanonical.payload_canonical]
  rfl

theorem readHeaders_encoded (s : SAT3) :
    readHeaders s.word = some (StackHeader.payload s.n,StackHeader.payload s.clauses.length,
      s.clauses.flatMap (listWord literalWord)) := by
  simp [readHeaders,SAT3.word,listWord,checked_natWord]

theorem loadHeaders_encoded (s : SAT3) (base : Store 5) :
    ∃ t ≤ 4*s.word.length+13, loadHeaders.Run (registers base s.word [] [] []) t
      (registers (put base 5 (StackHeader.payload s.n ++ base 5))
        (s.clauses.flatMap (listWord literalWord)) (StackHeader.payload s.clauses.length).reverse
        [] [true]) :=
  loadHeaders_ok base (readHeaders_encoded s)

theorem bad_headers_no_source (w : Word) (h : readHeaders w = none) :
    readCanonical w = none ∧ ¬ SAT3Language w := by
  have hp : ∀ s : SAT3, s.word ≠ w := by
    intro s he
    have hh := readHeaders_encoded s
    rw [he,h] at hh
    contradiction
  have hc : readCanonical w = none := by
    cases hq : readCanonical w with
    | none => rfl
    | some s => exact (hp s (readCanonical_sound hq)).elim
  exact ⟨hc,(canonicalWord_invalid hc false false 0).2⟩

theorem bad_headers_promised_no (w : Word) (h : readHeaders w = none) (z signed : Bool) (g : Nat) :
    totalInstance w z signed g = fallbackInstance z signed g ∧
      ¬ (totalInstance w z signed g).yes (if z then 0 else 1) := by
  obtain ⟨hc,hn⟩ := bad_headers_no_source w h
  exact ⟨by simp [totalInstance,canonicalInstance,hc], fun hy =>
    hn ((totalInstance_semantics w z signed g).mp hy)⟩

#print axioms loadHeaders_encoded
#print axioms bad_headers_no_source
#print axioms bad_headers_promised_no

end WidthPaper.ReductionComplete.FrameLoad

