import Paper7SATBridge
import Encoding

namespace WidthPaper.FromCircuit

open Paper7 CircuitEncoding Emitter

abbrev instanceOf {w : Nat} (c : Circuit (Fin w)) := WidthPaper.VII.satInstance c

theorem accepted_iff {w : Nat} (c : Circuit (Fin w)) :
    SAT3Language (instanceOf c).word ↔ ∃ x, c.eval x = true :=
  WidthPaper.VII.sat_word_iff c

def satFields (x : SAT3) : List Field :=
  natField x.n :: fieldList (fieldList literalFields) x.clauses

theorem fields_encode (x : SAT3) : fieldsEncode (satFields x) = x.word := by
  simp [satFields,SAT3.word]

theorem encode_run (x : SAT3) :
    ∃ t ≤ 6*x.word.length+2,
      (Program.primitive serializer).Runs (fieldsWire (satFields x)) t x.word := by
  obtain ⟨t,ht,hr⟩ := serializer_run (satFields x)
  have hs := fields_wire_le (satFields x)
  rw [fields_encode] at hr hs
  exact ⟨t,by omega,hr⟩

private theorem flat_length {α β : Type} (f : α → List β) (xs : List α) (b : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa [List.flatMap_cons,Nat.succ_mul,Nat.add_comm] using
      Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem sat_word_bound (x : SAT3) (U : Nat) (hn : x.n ≤ U) (hc : x.clauses.length ≤ U)
    (hu : 3 ≤ U) :
    x.word.length ≤ 2*(2*(U+1)+1) + U*((2*(U+1)+1)+3*((2*(U+1)+1)+1)) := by
  let b := 2*(U+1)+1
  have field {v : Nat} (hv : v ≤ U) : (natWord v).length ≤ b := by
    have h := natWord_bound hv
    have hl := Nat.log_le_self 2 U
    dsimp [b]; omega
  have lit (l : Literal x.n) : (literalWord l).length ≤ b+1 := by
    have h := field (l.index.isLt.le.trans hn)
    simpa [literalWord] using Nat.succ_le_succ h
  have clause (c) (hm : c ∈ x.clauses) : (listWord literalWord c).length ≤ b+3*(b+1) := by
    have h := x.sizeClause c hm
    simp only [listWord,List.length_append]
    exact Nat.add_le_add (field (h.trans hu))
      ((flat_length _ c _ fun l _ => lit l).trans (Nat.mul_le_mul_right _ h))
  have clauses := (flat_length _ x.clauses _ clause).trans (Nat.mul_le_mul_right _ hc)
  have nbound := field hn
  have header := field hc
  change x.word.length ≤ 2*b + U*(b+3*(b+1))
  change (natWord x.n ++ (natWord x.clauses.length ++ x.clauses.flatMap (listWord literalWord))).length ≤ _
  simp only [List.length_append]
  omega

/-- The same actual word has the right SAT decision and a primitive writer with
a quadratic bound in input-wire and gate counts. The input to this writer is
the encoded field stream, whose generation from a verifier is a separate phase. -/
theorem circuit_serializer {w : Nat} (c : Circuit (Fin w)) :
    let U := w+4*c.gates+4
    (SAT3Language (instanceOf c).word ↔ ∃ a, c.eval a = true) ∧
      ∃ t ≤ 6*(2*(2*(U+1)+1)+U*((2*(U+1)+1)+3*((2*(U+1)+1)+1)))+2,
        (Program.primitive serializer).Runs (fieldsWire (satFields (instanceOf c))) t
          (instanceOf c).word := by
  dsimp only
  refine ⟨accepted_iff c,?_⟩
  obtain ⟨t,ht,hr⟩ := encode_run (instanceOf c)
  have bound := sat_word_bound (instanceOf c) (w+4*c.gates+4) (by change w+c.gates ≤ _; omega)
    ((WidthPaper.VII.clause_size c).trans (by omega)) (by omega)
  exact ⟨t,by omega,hr⟩

#print axioms accepted_iff
#print axioms sat_word_bound
#print axioms circuit_serializer
end WidthPaper.FromCircuit
