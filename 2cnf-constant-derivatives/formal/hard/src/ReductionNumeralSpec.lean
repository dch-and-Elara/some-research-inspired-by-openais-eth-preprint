import ReductionNumeral

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

private theorem readPrefix_decomp {w rest : Word} {n : Nat}
    (h : readPrefixLength w = some (n,rest)) :
    w = List.replicate n true ++ false :: rest := by
  induction w generalizing n rest with
  | nil => simp [readPrefixLength] at h
  | cons b bs ih =>
    cases b
    · have eq : (0,bs) = (n,rest) := Option.some.inj h
      cases eq
      rfl
    · cases hs : readPrefixLength bs with
      | none => simp [readPrefixLength,hs] at h
      | some a =>
        obtain ⟨t,tail⟩ := a
        have eq : (t+1,tail) = (n,rest) := by
          simpa [readPrefixLength,hs] using h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        rw [ih hs,List.replicate_succ,List.cons_append]

theorem checkedNumeral_value {w ds rest : Word} (h : checkedNumeral w = some (ds,rest)) :
    readNat w = some (readDigits 0 ds,rest) ∧
      w = List.replicate ds.length true ++ false :: (ds++rest) := by
  unfold checkedNumeral at h
  cases hp : readPrefixLength w with
  | none => simp [hp] at h
  | some z =>
    obtain ⟨n,tail⟩ := z
    by_cases hn : n ≤ tail.length
    · have ht : tail.take n = ds ∧ tail.drop n = rest := by
        simp [hp,hn] at h
        exact h.2
      have hlen : ds.length = n := by
        rw [← ht.1,List.length_take,Nat.min_eq_left hn]
      have hall : ds++rest = tail := by rw [← ht.1,← ht.2,List.take_append_drop]
      exact ⟨by simp [readNat,hp,hn,ht.1,ht.2],
        by rw [hlen,hall]; exact readPrefix_decomp hp⟩
    · simp [hp,hn] at h

theorem checkedNumeral_machine {w ds rest : Word} (h : checkedNumeral w = some (ds,rest)) :
    ∃ t ≤ 2*w.length+5, (Program.primitive numeralScanner).Runs w t [canonicalDigits ds] := by
  obtain ⟨_,eq⟩ := checkedNumeral_value h
  obtain ⟨t,ht,run⟩ := numeralScanner_runs ds rest
  rw [← eq] at run
  have small : ds.length ≤ w.length := by rw [eq]; simp
  exact ⟨t,by omega,run⟩

#print axioms checkedNumeral_value
#print axioms checkedNumeral_machine

theorem checkedNumeral_short (n : Nat) (ds : Word) (h : ds.length < n) :
    checkedNumeral (List.replicate n true ++ false :: ds) = none := by
  simp [checkedNumeral,readPrefixLength_encoded,not_le_of_gt h]

theorem malformed_frame_word (ds suffix : Word)
    (bad : canonicalDigits ds = false) :
    ∃ t ≤ 2*ds.length+5, (Program.primitive numeralScanner).Runs
      (List.replicate ds.length true ++ false :: (ds++suffix)) t [false] := by
  have h := numeralScanner_runs ds suffix
  rw [bad] at h
  exact h

#print axioms malformed_frame_word



end WidthPaper.ReductionComplete





