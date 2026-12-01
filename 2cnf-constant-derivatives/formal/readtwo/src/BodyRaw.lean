import BodyLoop

namespace WidthPaper.ReadTwo.Complete.BodyMachine

open StackBinaryCounter (value)

set_option autoImplicit false
set_option maxHeartbeats 3200000

private theorem numberForm (w : Word) :
    readNumbers w = (Field.parseHeader w).bind fun (n,k,c,t) =>
      (readNumBody n t.length (readDigits 0 c) t).map (fun cs => (n,k,cs)) := by
  unfold readNumbers Field.parseHeader
  cases readCanonical w with
  | none => rfl
  | some p =>
    obtain ⟨n,r⟩ := p
    simp only [bind,Option.bind]
    cases readCanonical r with
    | none => rfl
    | some p =>
      obtain ⟨k,s⟩ := p
      dsimp only
      cases readCanonical s with
      | none => rfl
      | some p =>
        obtain ⟨c,t⟩ := p
        dsimp only
        cases readNumBody n t.length (readDigits 0 c) t <;> rfl

private theorem headerBounds {w n k c t : Word} (h : Field.parseHeader w = some (n,k,c,t)) :
    n.length ≤ w.length ∧ c.length ≤ w.length ∧ t.length ≤ w.length ∧ StackCanonical.canonical n = true := by
  cases e : readCanonical w with
  | none => simp [Field.parseHeader,e] at h
  | some p =>
    obtain ⟨n',r⟩ := p
    cases f : readCanonical r with
    | none => simp [Field.parseHeader,e,f] at h
    | some p =>
      obtain ⟨k',s⟩ := p
      cases u : readCanonical s with
      | none => simp [Field.parseHeader,e,f,u] at h
      | some p =>
        obtain ⟨c',t'⟩ := p
        simp [Field.parseHeader,e,f,u] at h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        refine ⟨?_,?_,?_,(readCanonical_exact e).1⟩ <;>
          rw [(readCanonical_exact e).2,(readCanonical_exact f).2,(readCanonical_exact u).2] <;>
          simp only [numberWord,List.length_append,List.length_replicate,List.length_cons,List.length_nil] <;> omega

private theorem value_reverse (digits : Word) : value digits.reverse = readDigits 0 digits := by
  induction digits using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds b ih =>
    rw [List.reverse_append,List.reverse_singleton,StackCanonical.readDigits_append,← ih]
    change bitNat b + 2*value ds.reverse = 2*value ds.reverse+bitNat b
    omega

/-- All raw words, including trailing bits, malformed literals, and huge
declared counts. A successful physical run retains the original binary
header and every signed occurrence, in order. -/
theorem validate_raw (w : Word) :
    ∃ t ≤ 90*(w.length+2)^2, ∃ g,
      StackSteps machine (machine.initial w) t g ∧
      match readNumbers w with
      | none => g.state = reject
      | some (n,k,cs) => ∃ garbage, g = cfg accept (plain [] n.reverse k.reverse garbage (signedStream cs).reverse) := by
  obtain ⟨t,ht,f,run,hf⟩ := Field.header_steps w
  have rr := header_steps run
  have start : machine.initial w = cfg (addr 0 0) (extendHeader
      (Field.headerFrame 0 (Field.frame 0 w [] [] [] []) (fun _ => [])).stack [] []) := by
    apply congrArg (cfg (addr 0 0))
    funext i
    fin_cases i <;> rfl
  rw [numberForm]
  cases e : Field.parseHeader w with
  | none =>
    have h : f.state = (25 : Fin 26) := Fin.ext (by simpa only [e] using hf)
    have bad : StackSteps machine (cfg (child (by decide) 0 f.state) (extendHeader f.stack [] [])) 1
        (cfg reject (extendHeader f.stack [] [])) := by
      rw [h]
      exact step (op := keep) rfl rfl
    refine ⟨t+1,by nlinarith [Nat.zero_le (w.length^2)],cfg reject (extendHeader f.stack [] []),?_,rfl⟩
    rw [start]
    exact rr.trans bad
  | some p =>
    obtain ⟨n,k,c,body⟩ := p
    obtain ⟨hn,hcnt,hw,canon⟩ := headerBounds e
    simp only [e] at hf
    subst f
    have enter : StackSteps machine (cfg (addr 0 24) (plain body n.reverse k.reverse c.reverse []))
        1 (cfg (addr 1 0) (plain body n.reverse k.reverse c.reverse [])) := step (op := keep) rfl rfl
    obtain ⟨s,hs,g,loop,hg⟩ := bodyLoop w.length body.length body n k.reverse c.reverse []
      (by rfl) hw hn (by simpa using hcnt) canon
    have bound := Nat.mul_le_mul_right (limit w.length) (Nat.add_le_add_right hw 1)
    refine ⟨t+1+s,?_,g,?_,?_⟩
    · unfold limit at bound hs
      nlinarith [Nat.zero_le (w.length^2)]
    · rw [start]
      exact (rr.trans enter).trans loop
    · rw [value_reverse] at hg
      cases eq : readNumBody n body.length (readDigits 0 c) body <;> simpa [eq] using hg

#print axioms validate_raw
end WidthPaper.ReadTwo.Complete.BodyMachine
