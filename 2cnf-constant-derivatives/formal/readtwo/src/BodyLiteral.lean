import BodyBanks
import BodyEmit

namespace WidthPaper.ReadTwo.Complete.BodyMachine

set_option autoImplicit false
set_option maxHeartbeats 3600000

def literalStart (more : Bool) : Label := if more then addr 4 0 else addr 3 0

private theorem badLiteral (more : Bool) (g : Frame LiteralRead.machine) (k c a : Word)
    (bad : g.state.val = 15 ∨ g.state.val = 8 ∨ g.state.val = 13) :
    StackSteps machine (cfg (child (by decide) (if more then 4 else 3) g.state) (extendLiteral g.stack k c a))
      1 (cfg reject (extendLiteral g.stack k c a)) := by
  apply step (op := keep)
  · rcases bad with h | h | h <;>
      change _ = some (reject,keep) <;>
      rw [show g.state = (⟨_,by decide⟩ : Fin 16) from Fin.ext h] <;>
      cases more <;> rfl
  · rfl

theorem readLit_size {bound w tail : Word} {l : NumLiteral}
    (h : readNumLiteral bound w = some (l,tail)) : l.2.length+tail.length < w.length := by
  cases w with
  | nil => contradiction
  | cons sign w =>
    cases e : readCanonical w with
    | none => simp [readNumLiteral,e] at h
    | some p =>
      obtain ⟨ds,s⟩ := p
      by_cases ok : StackIdRange.less (false,false) ds bound = true
      · simp [readNumLiteral,e,ok] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [(readCanonical_exact e).2]
        simp [numberWord]
        omega
      · simp [readNumLiteral,e,ok] at h

theorem oneLiteral (more : Bool) (w n k c a : Word) (hc : StackCanonical.canonical n = true) :
    ∃ t ≤ 8*w.length+2*n.length+16, ∃ g,
      StackSteps machine (cfg (literalStart more) (plain w n.reverse k c a)) t g ∧
      match readNumLiteral n w with
      | none => g.state = reject
      | some (l,tail) => g = cfg (postLiteral more) (plain tail n.reverse k c
          (if more then (signedField l).reverse++a else false::((signedField l).reverse++a))) := by
  obtain ⟨t,ht,f,h,hf⟩ := LiteralRead.readLiteral_steps w n hc
  let last := child (m := LiteralRead.machine) (by decide) (if more then 4 else 3) f.state
  have run : StackSteps machine (cfg (literalStart more) (plain w n.reverse k c a)) t
      (cfg last (extendLiteral f.stack k c a)) := by
    cases more
    · exact literalLast_steps k c a h
    · exact literalFirst_steps k c a h
  cases e : readNumLiteral n w with
  | none =>
    simp only [e] at hf
    exact ⟨t+1,by omega,_,run.trans (badLiteral more f k c a hf),rfl⟩
  | some p =>
    obtain ⟨l,tail⟩ := p
    simp only [e] at hf
    subst f
    obtain ⟨u,hu,post⟩ := emitLiteral more tail n.reverse k c a l
    have sz := readLit_size e
    have same : last = afterLiteral more := by cases more <;> rfl
    rw [same] at run
    exact ⟨t+u,by omega,_,run.trans post,rfl⟩

def parseLits (n : Word) (k : Nat) (w : Word) : Option (NumClause × Word) :=
  match k with
  | 0 => some ([],w)
  | 1 => do
    let (l,t) ← readNumLiteral n w
    pure ([l],t)
  | 2 => do
    let (l,t) ← readNumLiteral n w
    let (r,u) ← readNumLiteral n t
    pure ([l,r],u)
  | _ => none

theorem arity_clause (n w : Word) :
    readNumClause n w = (ClauseArity.readArity w).bind (fun (k,t) => parseLits n k t) := by
  cases e : readCanonical w with
  | none => simp [readNumClause,ClauseArity.readArity,e]
  | some p =>
    obtain ⟨ds,tail⟩ := p
    simp only [readNumClause,ClauseArity.readArity,e,bind,Option.bind]
    split <;> first | rfl | skip
    have bad : ClauseArity.arity ds = none := by
      unfold ClauseArity.arity
      split <;> first | contradiction | rfl
    rw [bad]

#print axioms oneLiteral
#print axioms arity_clause
end WidthPaper.ReadTwo.Complete.BodyMachine
