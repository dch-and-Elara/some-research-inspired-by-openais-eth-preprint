import BodyLiteral

namespace WidthPaper.ReadTwo.Complete.BodyMachine

set_option autoImplicit false
set_option maxHeartbeats 3500000

private theorem arity_sizes {w tail : Word} {k : Nat} (h : ClauseArity.readArity w = some (k,tail)) :
    k ≤ 2 ∧ tail.length < w.length := by
  cases e : readCanonical w with
  | none => simp [ClauseArity.readArity,e] at h
  | some p =>
    obtain ⟨ds,r⟩ := p
    cases a : ClauseArity.arity ds with
    | none => simp [ClauseArity.readArity,e,a] at h
    | some i =>
      simp [ClauseArity.readArity,e,a] at h
      obtain ⟨rfl,rfl⟩ := h
      constructor
      · unfold ClauseArity.arity at a
        split at a <;> simp_all <;> omega
      · rw [(readCanonical_exact e).2]
        simp [numberWord]
        omega

def endClause (tail n k cnt acc : Word) (c : NumClause) :=
  cfg (addr 1 0) (plain tail n.reverse k cnt ((signedClause c).reverse++acc))

private theorem afterArity (arity : Nat) (small : arity ≤ 2) (w n k cnt a : Word)
    (hc : StackCanonical.canonical n = true) :
    ∃ t ≤ 16*w.length+4*n.length+34, ∃ g,
      StackSteps machine
        (cfg (child (m := ClauseArity.machine) (by decide) 2 (ClauseArity.readyState arity))
          (plain w n.reverse k cnt a)) t g ∧
      match parseLits n arity w with
      | none => g.state = reject
      | some (c,tail) => g = endClause tail n k cnt a c := by
  interval_cases arity
  · let op : Bank StackOp := fun i => if i.val = 9 then .push false else .keep
    refine ⟨1,by omega,endClause w n k cnt a [],?_,rfl⟩
    apply step (op := op) rfl
    funext i
    fin_cases i <;> rfl
  · have start : StackSteps machine (cfg (addr 2 14) (plain w n.reverse k cnt a)) 1
        (cfg (literalStart false) (plain w n.reverse k cnt a)) := step (op := keep) rfl rfl
    obtain ⟨t,ht,g,run,hg⟩ := oneLiteral false w n k cnt a hc
    refine ⟨1+t,by omega,g,start.trans run,?_⟩
    cases e : readNumLiteral n w with
    | none => simpa [parseLits,e] using hg
    | some p =>
      obtain ⟨l,tail⟩ := p
      simpa [parseLits,e,endClause,signedClause,List.reverse_append] using hg
  · have start : StackSteps machine (cfg (addr 2 12) (plain w n.reverse k cnt a)) 1
        (cfg (literalStart true) (plain w n.reverse k cnt a)) := step (op := keep) rfl rfl
    obtain ⟨t,ht,g,run,hg⟩ := oneLiteral true w n k cnt a hc
    cases e : readNumLiteral n w with
    | none => exact ⟨1+t,by omega,g,start.trans run,by simpa [parseLits,e] using hg⟩
    | some p =>
      obtain ⟨l,r⟩ := p
      simp only [e,if_true] at hg
      subst g
      have size := readLit_size e
      obtain ⟨s,hs,f,rr,hf⟩ := oneLiteral false r n k cnt ((signedField l).reverse++a) hc
      refine ⟨1+t+s,by omega,f,(start.trans run).trans rr,?_⟩
      cases e' : readNumLiteral n r with
      | none => simpa [parseLits,e,e'] using hf
      | some p =>
        obtain ⟨v,tail⟩ := p
        simpa [parseLits,e,e',endClause,signedClause,List.reverse_append,List.append_assoc] using hf

theorem oneClause (w n k cnt a : Word) (hc : StackCanonical.canonical n = true) :
    ∃ t ≤ 19*w.length+4*n.length+49, ∃ g,
      StackSteps machine (cfg (addr 2 0) (plain w n.reverse k cnt a)) t g ∧
      match readNumClause n w with
      | none => g.state = reject
      | some (cl,tail) => g = endClause tail n k cnt a cl ∧ tail.length < w.length := by
  obtain ⟨t,ht,f,run,hf⟩ := ClauseArity.readArity_steps w
  have rr := arity_steps n.reverse k cnt a run
  rw [arity_clause]
  cases e : ClauseArity.readArity w with
  | none =>
    have bad : f.state = (7 : Fin 16) := Fin.ext (by simpa only [e] using hf)
    have fail : StackSteps machine
        (cfg (child (by decide) 2 f.state) (extendArity f.stack n.reverse k cnt a [])) 1
        (cfg reject (extendArity f.stack n.reverse k cnt a [])) := by
      rw [bad]
      exact step (op := keep) rfl rfl
    exact ⟨t+1,by omega,_,rr.trans fail,rfl⟩
  | some p =>
    obtain ⟨q,r⟩ := p
    simp only [e] at hf
    subst f
    obtain ⟨small,short⟩ := arity_sizes e
    obtain ⟨s,hs,g,h,hg⟩ := afterArity q small r n k cnt a hc
    refine ⟨t+s,by omega,g,rr.trans h,?_⟩
    simp only [Option.bind_some]
    cases eq : parseLits n q r with
    | none => simpa only [eq] using hg
    | some p =>
      obtain ⟨cl,tail⟩ := p
      simp only [eq] at hg
      have hn := (StackCanonical.canonical_payload_iff n).mp hc
      have he : readNumClause n w = some (cl,tail) := by rw [arity_clause,e]; exact eq
      rw [hn] at he
      obtain ⟨c,_,_,hw⟩ := readNumClause_exact _ he
      have positive : 0 < (listWord literalWord c).length := by
        simp [listWord,natWord]
      exact ⟨hg,by rw [hw,List.length_append]; omega⟩

#print axioms oneClause
end WidthPaper.ReadTwo.Complete.BodyMachine
