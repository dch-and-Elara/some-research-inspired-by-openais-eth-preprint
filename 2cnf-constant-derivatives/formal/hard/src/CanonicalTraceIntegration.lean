import TraceIntegration
import CanonicalSchedule

namespace WidthPaper.CanonicalTrace

open CNFTrace

theorem normalized_length (s : SAT3) : (normalized s).length ≤ s.clauses.length := by
  rw [normalized,List.length_mergeSort]
  exact (List.dedup_sublist _).length_le.trans
    (List.length_filter_le _ _ |>.trans (by simp))

/-- Densification counts IDs in surviving clauses, including on inputs
where a tautology is the only occurrence of an ID. -/
def prune (s : SAT3) : SAT3 :=
  ⟨s.n,normalized s,fun c hc => by
    obtain ⟨⟨raw,hr,rfl⟩,_⟩ := (mem_normalized s c).mp hc
    have hlen : (normalizeClause raw).length ≤ raw.length := by
      rw [normalizeClause,List.length_mergeSort]
      exact (List.dedup_sublist _).length_le
    exact hlen.trans (s.sizeClause raw hr)⟩

def source (s : SAT3) : SAT3 := Emitter.canonicalDense (prune s)

theorem source_word (s : SAT3) : SAT3Language (source s).word ↔ SAT3Language s.word :=
  (sat3_language_encoded _).trans ((Emitter.canonicalDense_yes (prune s)).trans
    ((normalized_sat s).trans (sat3_language_encoded _).symm))

theorem clause_word_bound (s : SAT3) : s.clauses.length ≤ s.word.length := by
  have h (cs : List (List (Literal s.n))) : cs.length ≤
      (cs.flatMap (listWord literalWord)).length := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hp : 1 ≤ (listWord literalWord c).length := by
        simp only [listWord,natWord,List.length_append,List.length_cons,List.length_nil,
          List.length_replicate]
        omega
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [SAT3.word,listWord,List.length_append]
  have := h s.clauses
  omega

theorem source_bit_bound (s : SAT3) : (source s).n ≤ 3*s.word.length :=
  (Emitter.canonicalDense_count (prune s)).trans
    (Nat.mul_le_mul_left 3 ((normalized_length s).trans (clause_word_bound s)))

theorem row_count_bound (s : SAT3) : (normalized (source s)).length ≤ s.word.length := by
  have hl : (source s).clauses.length = (normalized s).length := by
    simp [source,Emitter.canonicalDense,prune]
  exact (normalized_length _).trans (hl ▸ (normalized_length s).trans (clause_word_bound s))

theorem address_bit_bound (s : SAT3) : addressWidth (source s) ≤ Nat.clog 2 s.word.length :=
  Nat.clog_mono_right 2 (row_count_bound s)

theorem padded_count_bound (s : SAT3) (h : 0 < (normalized (source s)).length) :
    (normalized (source s)).length ≤ 2 ^ addressWidth (source s) ∧
      2 ^ addressWidth (source s) ≤ 2*s.word.length := by
  let m := (normalized (source s)).length
  change m ≤ 2 ^ Nat.clog 2 m ∧ 2 ^ Nat.clog 2 m ≤ 2*s.word.length
  refine ⟨Nat.le_pow_clog (by decide) m,?_⟩
  have hpow : 2 ^ Nat.clog 2 m ≤ 2 ^ (Nat.log 2 m + 1) :=
    Nat.pow_le_pow_right (by decide) ((Nat.clog_le_iff_le_pow (by decide)).mpr
      (Nat.lt_pow_succ_log_self (by decide) m).le)
  have hb : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (Nat.ne_of_gt h)
  have hm : m ≤ s.word.length := row_count_bound s
  exact hpow.trans (by rw [pow_succ]; omega)

theorem canonical_table (s : SAT3) :
    Emitter.denseCNF (prune s) =
      ((source s).n,(normalized (source s)).map (List.map Emitter.rawLiteral)) := rfl

/-- A numerical address, including any repeated final row, gives exactly
the set the checked scanner uses for that address. -/
theorem padded_row (s : SAT3) (h : 0 < (normalized (source s)).length)
    (j : Fin (2 ^ addressWidth (source s))) :
    (Emitter.cachedRows (source s) h).get j = rowClause (source s) h j :=
  Emitter.cachedRows_at _ _ _

theorem positive (s : SAT3) (zero : Bool)
    (bags : List (List (EmittedVertices (source s) zero))) :
    (tracePositive (source s) zero bags).yes (if zero then 0 else 1) ↔ SAT3Language s.word :=
  (tracePositive_iff_encoded_sat (source s) zero bags).trans (source_word s)

open CopyParity CopyParity.CNF in
theorem signed {L n : Nat} (s : SAT3) (zero : Bool)
    (number : CycleCopy (EmittedVertices (source s) zero) L ≃ Fin n)
    (ports : List (PortEdge (EmittedVertices (source s) zero) L))
    (hports : ports ≠ [])
    (he : CNFLayout.PortEdgesAgree (emitList (source s) zero).toFinset ports)
    (F : Formula (CycleCopy (EmittedVertices (source s) zero) L))
    (hF : F.Perm (portCycleFormula ports))
    (bags : List (List (CycleCopy (EmittedVertices (source s) zero) L))) :
    let N := (compile (source s) zero).finite.elems.card
    let K := (compile (source s) zero).threshold
    let B := if zero then (L+1)*K else N*(L+1)-N+K
    (formulaInstance number F B bags).yes (if zero then 0 else 1) ↔ SAT3Language s.word :=
  (traceSigned_iff_encoded_sat (source s) zero number ports hports he F hF bags).trans
    (source_word s)

end WidthPaper.CanonicalTrace

#print axioms WidthPaper.CanonicalTrace.source_word
#print axioms WidthPaper.CanonicalTrace.source_bit_bound
#print axioms WidthPaper.CanonicalTrace.padded_count_bound
#print axioms WidthPaper.CanonicalTrace.padded_row
#print axioms WidthPaper.CanonicalTrace.positive
#print axioms WidthPaper.CanonicalTrace.signed

