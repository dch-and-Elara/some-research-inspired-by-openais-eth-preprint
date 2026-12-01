import BodyClause

namespace WidthPaper.ReadTwo.Complete.BodyMachine

open StackBinaryCounter (value)

set_option autoImplicit false
set_option maxHeartbeats 4000000

def limit (L : Nat) := 26*L+60

/-- Fuel bounds the remaining bits. The hardware loop uses the binary
clause count and input delimiters, with no unary copy of that count. -/
theorem bodyLoop (L fuel : Nat) (w n k cnt a : Word)
    (hw : w.length ≤ fuel) (hf : fuel ≤ L) (hn : n.length ≤ L) (hcnt : cnt.length ≤ L)
    (hc : StackCanonical.canonical n = true) :
    ∃ t ≤ (fuel+1)*limit L, ∃ g,
      StackSteps machine (cfg (addr 1 0) (plain w n.reverse k cnt a)) t g ∧
      match readNumBody n fuel (value cnt) w with
      | none => g.state = reject
      | some cs => ∃ garbage, g = cfg accept (plain [] n.reverse k garbage ((signedStream cs).reverse++a)) := by
  have countStep (w cnt a : Word) :
      ∃ t ≤ 2*cnt.length+3, ∃ borrow rest,
        StackSteps machine (cfg (addr 1 0) (plain w n.reverse k cnt a)) t
          (cfg (child (m := ClauseCount.machine) (by decide) 1 (ClauseCount.exitState borrow))
            (plain w n.reverse k rest a)) ∧
        rest.length = cnt.length ∧ (borrow = true ↔ value cnt = 0) ∧
        (borrow = false → value rest+1 = value cnt) := by
    obtain ⟨t,ht,b,r,h,l,z,v⟩ := ClauseCount.checkCount w [] cnt
    exact ⟨t,ht,b,r,count_steps n.reverse k a h,l,z,v⟩
  induction fuel generalizing w cnt a with
  | zero =>
    have empty : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    obtain ⟨t,ht,b,r,h,hr,z,v⟩ := countStep [] cnt a
    cases b
    · have nonzero : value cnt ≠ 0 := by intro he; exact Bool.noConfusion (z.mpr he)
      have go : StackSteps machine (cfg (addr 1 5) (plain [] n.reverse k r a)) 1
          (cfg (addr 2 0) (plain [] n.reverse k r a)) := step (op := keep) rfl rfl
      obtain ⟨s,hs,g,hc',hg⟩ := oneClause [] n k r a hc
      have bad : g.state = reject := hg
      refine ⟨t+1+s,?_,g,(h.trans go).trans hc',?_⟩
      · simp only [limit,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.one_mul] at hs ⊢
        omega
      · simpa [readNumBody,nonzero] using bad
    · have go : StackSteps machine (cfg (addr 1 4) (plain [] n.reverse k r a)) 1
          (cfg accept (plain [] n.reverse k r a)) := step (op := keep) rfl rfl
      refine ⟨t+1,by simp [limit]; omega,_,h.trans go,?_⟩
      simp [readNumBody,z.mp rfl,signedStream]
      exact ⟨r,rfl⟩
  | succ fuel ih =>
    obtain ⟨t,ht,b,r,h,hr,z,v⟩ := countStep w cnt a
    cases b
    · have nonzero : value cnt ≠ 0 := by intro he; exact Bool.noConfusion (z.mpr he)
      have decr : value cnt-1 = value r := by have := v rfl; omega
      have go : StackSteps machine (cfg (addr 1 5) (plain w n.reverse k r a)) 1
          (cfg (addr 2 0) (plain w n.reverse k r a)) := step (op := keep) rfl rfl
      obtain ⟨s,hs,g,cl,hg⟩ := oneClause w n k r a hc
      have pace : t+1+s ≤ limit L := by unfold limit; omega
      have cost : (fuel+1+1)*limit L = (fuel+1)*limit L+limit L := Nat.succ_mul _ _
      cases e : readNumClause n w with
      | none =>
        refine ⟨t+1+s,by rw [cost]; omega,g,(h.trans go).trans cl,?_⟩
        simpa [readNumBody,nonzero,e] using hg
      | some pair =>
        obtain ⟨c,tail⟩ := pair
        simp only [e] at hg
        obtain ⟨rfl,short⟩ := hg
        obtain ⟨u,hu,f,loop,hf'⟩ := ih tail r ((signedClause c).reverse++a)
          (by omega) (by omega) (by omega)
        refine ⟨t+1+s+u,by rw [cost]; omega,f,((h.trans go).trans cl).trans loop,?_⟩
        cases rest : readNumBody n fuel (value r) tail with
        | none => simpa [readNumBody,nonzero,e,decr,rest] using hf'
        | some cs =>
          simpa [readNumBody,nonzero,e,decr,rest,signedStream,List.reverse_append,List.append_assoc] using hf'
    · cases w with
      | nil =>
        have go : StackSteps machine (cfg (addr 1 4) (plain [] n.reverse k r a)) 1
            (cfg accept (plain [] n.reverse k r a)) := step (op := keep) rfl rfl
        have htime : t+1 ≤ limit L := by unfold limit; omega
        refine ⟨t+1,by rw [Nat.succ_mul]; omega,_,h.trans go,?_⟩
        simp [readNumBody,z.mp rfl,signedStream]
        exact ⟨r,rfl⟩
      | cons b bs =>
        have go : StackSteps machine (cfg (addr 1 4) (plain (b::bs) n.reverse k r a)) 1
            (cfg reject (plain (b::bs) n.reverse k r a)) := step (op := keep) rfl rfl
        have htime : t+1 ≤ limit L := by unfold limit; omega
        refine ⟨t+1,by rw [Nat.succ_mul]; omega,_,h.trans go,?_⟩
        simp [readNumBody,z.mp rfl,cfg]

#print axioms bodyLoop
end WidthPaper.ReadTwo.Complete.BodyMachine
