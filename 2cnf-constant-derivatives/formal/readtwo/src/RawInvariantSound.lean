import RawInvariant

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false
set_option maxHeartbeats 2300000

open StackCanonical

private theorem readCanonical_sound {w ds tail : Word} (h : readCanonical w = some (ds,tail)) :
    ds = StackHeader.payload (readDigits 0 ds) ∧ w = natWord (readDigits 0 ds)++tail := by
  obtain ⟨hc,hw⟩ := readCanonical_exact h
  have eq := (canonical_payload_iff _).mp hc
  refine ⟨eq,hw.trans ?_⟩
  exact congrArg (fun u => u++tail) ((congrArg numberWord eq).trans (numberWord_payload _))

theorem readNumLiteral_exact (n : Nat) {w t : Word} {l : NumLiteral}
    (h : readNumLiteral (StackHeader.payload n) w = some (l,t)) :
    ∃ lit : Literal n, l = recordOf lit ∧ w = literalWord lit++t := by
  cases w with
  | nil => simp [readNumLiteral] at h
  | cons b w =>
    cases e : readCanonical w with
    | none => simp [readNumLiteral,e] at h
    | some p =>
      obtain ⟨ds,tail⟩ := p
      by_cases hlt : StackIdRange.less (false,false) ds (StackHeader.payload n) = true
      · simp [readNumLiteral,e,hlt] at h
        rcases h with ⟨rfl,rfl,rfl⟩
        obtain ⟨hc,hw⟩ := readCanonical_exact e
        have res := StackIdRange.less_correct ds (StackHeader.payload n) hc (payload_canonical n)
        have digitValue : readDigits 0 (StackHeader.payload n) = n := toDigits_read n
        rw [digitValue] at res
        have idx : readDigits 0 ds < n := of_decide_eq_true (res.symm.trans hlt)
        refine ⟨⟨⟨readDigits 0 ds,idx⟩,b⟩,?_,?_⟩
        · exact congrArg (Prod.mk b) ((canonical_payload_iff _).mp hc)
        · have canon := (canonical_payload_iff _).mp hc
          have hn := (congrArg numberWord canon).trans (numberWord_payload (readDigits 0 ds))
          rw [hw,hn]
          rfl
      · simp [readNumLiteral,e,hlt] at h

theorem readNumClause_exact (n : Nat) {w t : Word} {c : NumClause}
    (h : readNumClause (StackHeader.payload n) w = some (c,t)) :
    ∃ cl : Clause n, cl.length ≤ 2 ∧ c = cl.map recordOf ∧ w = listWord literalWord cl++t := by
  cases e : readCanonical w with
  | none => simp [readNumClause,e] at h
  | some p =>
    obtain ⟨ds,tail⟩ := p
    have ⟨_,enc⟩ := readCanonical_sound e
    simp only [readNumClause,e,bind,Option.bind] at h
    split at h
    · obtain ⟨rfl,rfl⟩ := Option.some.inj h
      exact ⟨[],by simp,rfl,by simpa [listWord] using enc⟩
    · cases l : readNumLiteral (StackHeader.payload n) tail with
      | none => simp [l] at h
      | some p =>
        obtain ⟨lit,rest⟩ := p
        simp [l] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨q,rfl,hq⟩ := readNumLiteral_exact n l
        exact ⟨[q],by simp,rfl,by rw [hq] at enc; simpa [listWord,List.append_assoc] using enc⟩
    · cases left : readNumLiteral (StackHeader.payload n) tail with
      | none => simp [left] at h
      | some p =>
        obtain ⟨lit,rest⟩ := p
        cases right : readNumLiteral (StackHeader.payload n) rest with
        | none => simp [left,right] at h
        | some q =>
          obtain ⟨lit',rest'⟩ := q
          simp [left,right] at h
          rcases h with ⟨rfl,rfl⟩
          obtain ⟨a,rfl,ha⟩ := readNumLiteral_exact n left
          obtain ⟨b,rfl,hb⟩ := readNumLiteral_exact n right
          exact ⟨[a,b],by simp,rfl,by rw [ha,hb] at enc; simpa [listWord,List.append_assoc] using enc⟩
    · contradiction

theorem readNumBody_exact (n fuel count : Nat) {w : Word} {cs : List NumClause}
    (h : readNumBody (StackHeader.payload n) fuel count w = some cs) :
    ∃ orig : List (Clause n), orig.length = count ∧ (∀ c ∈ orig, c.length ≤ 2) ∧
      cs = orig.map (List.map recordOf) ∧ w = orig.flatMap (listWord literalWord) := by
  induction fuel generalizing count w cs with
  | zero =>
    by_cases he : count = 0 ∧ w = []
    · obtain ⟨rfl,rfl⟩ := he
      have h' : [] = cs := Option.some.inj h
      subst cs
      exact ⟨[],by simp⟩
    · simp [readNumBody,he] at h
  | succ fuel ih =>
    by_cases zero : count = 0
    · subst count
      by_cases empty : w = []
      · subst w
        have h' : [] = cs := Option.some.inj h
        subst cs
        exact ⟨[],by simp⟩
      · simp [readNumBody,empty] at h
    · cases e : readNumClause (StackHeader.payload n) w with
      | none => simp [readNumBody,zero,e] at h
      | some p =>
        obtain ⟨cl,tail⟩ := p
        cases exec : readNumBody (StackHeader.payload n) fuel (count-1) tail with
        | none => simp [readNumBody,zero,e,exec] at h
        | some rest =>
          have csEq : cl::rest = cs := by simpa [readNumBody,zero,e,exec] using h
          subst cs
          obtain ⟨c,hc,rfl,hw⟩ := readNumClause_exact n e
          obtain ⟨orig,hlen,ha,rfl,ht⟩ := ih _ exec
          refine ⟨c::orig,by simp; omega, ?_,rfl,by simp [hw,ht]⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hc
          · exact ha q hm

theorem readNumbers_exact {w n k : Word} {cs : List NumClause}
    (h : readNumbers w = some (n,k,cs)) :
    ∃ x : Raw2CNF, w = x.word ∧ n = StackHeader.payload x.n ∧
      k = StackHeader.payload x.budget ∧ cs = x.clauses.map (List.map recordOf) := by
  cases e : readCanonical w with
  | none => simp [readNumbers,e] at h
  | some p =>
    obtain ⟨n',s⟩ := p
    cases e' : readCanonical s with
    | none => simp [readNumbers,e,e'] at h
    | some p =>
      obtain ⟨k',t⟩ := p
      cases e'' : readCanonical t with
      | none => simp [readNumbers,e,e',e''] at h
      | some p =>
        obtain ⟨c,tail⟩ := p
        cases ebody : readNumBody n' tail.length (readDigits 0 c) tail with
        | none => simp [readNumbers,e,e',e'',ebody] at h
        | some cs' =>
          simp [readNumbers,e,e',e'',ebody] at h
          rcases h with ⟨rfl,rfl,rfl⟩
          obtain ⟨hn,hw⟩ := readCanonical_sound e
          obtain ⟨hk,hs⟩ := readCanonical_sound e'
          obtain ⟨_,ht⟩ := readCanonical_sound e''
          have eb : readNumBody (StackHeader.payload (readDigits 0 n')) tail.length (readDigits 0 c) tail =
              some cs' := by exact hn ▸ ebody
          obtain ⟨orig,hl,ha,he,hbody⟩ := readNumBody_exact (readDigits 0 n') _ _ eb
          refine ⟨⟨readDigits 0 n',orig,readDigits 0 k',ha⟩,?_,hn,hk,he⟩
          simp [Raw2CNF.word,listWord,hl,hw,hs,ht,hbody,List.append_assoc]

#print axioms readNumBody_exact
#print axioms readNumbers_exact
end WidthPaper.ReadTwo.Complete
