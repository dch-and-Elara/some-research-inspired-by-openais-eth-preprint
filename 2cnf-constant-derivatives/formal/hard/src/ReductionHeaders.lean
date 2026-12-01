import ReductionFrameLoad
import StackScans

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.FrameLoad

open FinalHard.Blocks

/-- The declared variable bound stays in bank 5 in most-significant-bit
order. The clause count is left in bank 2 in least-significant-bit order,
ready for a binary countdown while scanning clauses. -/
private def afterFirst : Block 5 := (move 2 5).seq ((clear 4).seq load)

def loadHeaders : Block 5 :=
  load.seq (Block.test (fun v => v 4 == some true) afterFirst Block.skip)

def readHeaders (w : Word) : Option (Word × Word × Word) := do
  let (vars,body) ← checkedNumeral w
  let (clauses,body) ← checkedNumeral body
  some (vars,clauses,body)

private theorem accepted (base : Store 5) (tail ds : Word) :
    (tops (registers base tail ds [] [true]) 4 == some true) = true := rfl

private theorem move_first (base : Store 5) (tail ds : Word) :
    (move (k := 5) 2 5).Run (registers base tail ds.reverse [] [true])
      (3*ds.length+1) (registers (put base 5 (ds++base 5)) tail [] [] [true]) := by
  have h := move_run (k := 5) 2 5 (by decide) (registers base tail ds.reverse [] [true])
  have hd : (registers base tail ds.reverse [] [true]) 2 = ds.reverse := rfl
  have ho : (registers base tail ds.reverse [] [true]) 5 = base 5 := rfl
  rw [hd,ho,List.length_reverse,List.reverse_reverse] at h
  have eq : put (put (registers base tail ds.reverse [] [true]) 2 []) 5 (ds ++ base 5) =
      registers (put base 5 (ds++base 5)) tail [] [] [true] := by
    funext i
    fin_cases i <;> rfl
  rwa [eq] at h

private theorem clear_verdict (base : Store 5) (tail : Word) :
    (clear (k := 5) 4).Run (registers base tail [] [] [true]) 4
      (registers base tail [] [] []) := by
  have h := clear_run 4 (registers base tail [] [] [true])
  have eq : put (registers base tail [] [] [true]) 4 [] =
        registers base tail [] [] [] := by
    funext i
    fin_cases i <;> rfl
  rwa [eq] at h

private theorem load_first (base : Store 5) {w ds tail : Word}
    (h : checkedNumeral w = some (ds,tail)) :
    load.Run (registers base w [] [] []) (2*ds.length+3)
      (registers base tail ds.reverse [] [true]) ∧
      w.length = 2*ds.length+1+tail.length := by
  obtain ⟨_,rfl⟩ := checkedNumeral_value h
  have ok : canonicalDigits ds = true := by
    rw [checked_frame] at h
    cases d : canonicalDigits ds <;> simp_all
  exact ⟨load_frame base ds tail ok,by simp; omega⟩

/-- This is a run on the original raw word, with both parsed header
fields and the unmodified body physically present in the final store. -/
theorem loadHeaders_ok (base : Store 5) {w vars clauses body : Word}
    (h : readHeaders w = some (vars,clauses,body)) :
    ∃ t ≤ 4*w.length+13,
      loadHeaders.Run (registers base w [] [] []) t
        (registers (put base 5 (vars++base 5)) body clauses.reverse [] [true]) := by
  unfold readHeaders at h
  cases a : checkedNumeral w with
  | none => simp [a] at h
  | some first =>
    obtain ⟨nd,tail⟩ := first
    cases b : checkedNumeral tail with
    | none => simp [a,b] at h
    | some second =>
      obtain ⟨cd,rest⟩ := second
      simp [a,b] at h
      obtain ⟨en,ec,eb⟩ := h
      subst vars
      subst clauses
      subst body
      obtain ⟨r1,l1⟩ := load_first base a
      let mid := put base 5 (nd ++ base 5)
      obtain ⟨r2,l2⟩ := load_first mid b
      have out := Block.seq_run (move_first base tail nd)
        (Block.seq_run (clear_verdict mid tail) r2)
      have run := Block.seq_run r1 (Block.test_yes (cond := fun v => v 4 == some true) (no := Block.skip) (accepted base tail nd.reverse) out)
      exact ⟨_,by omega,run⟩

theorem loadHeaders_bad (base : Store 5) (w : Word) (h : readHeaders w = none) :
    ∃ t ≤ 4*w.length+13,
      ∃ final, loadHeaders.Run (registers base w [] [] []) t final ∧ final 4 = [false] := by
  unfold readHeaders at h
  cases a : checkedNumeral w with
  | none =>
    obtain ⟨t,ht,s,hr,hs⟩ := load_rejects base w a
    have stop : (tops s 4 == some true) = false := by simp [tops,hs]
    exact ⟨t+2,by omega,s,Block.seq_run hr (Block.test_no (cond := fun v => v 4 == some true) (yes := afterFirst) stop (Block.skip_run s)),hs⟩
  | some first =>
    obtain ⟨nd,tail⟩ := first
    have b : checkedNumeral tail = none := by
      cases eq : checkedNumeral tail with
      | none => rfl
      | some pair => simp [a,eq] at h
    obtain ⟨r1,l1⟩ := load_first base a
    let mid := put base 5 (nd ++ base 5)
    obtain ⟨t,ht,s,hr,hs⟩ := load_rejects mid tail b
    have out := Block.seq_run (move_first base tail nd)
      (Block.seq_run (clear_verdict mid tail) hr)
    have run := Block.seq_run r1 (Block.test_yes (cond := fun v => v 4 == some true) (no := Block.skip) (accepted base tail nd.reverse) out)
    exact ⟨_,by omega,s,run,hs⟩

#print axioms loadHeaders_ok
#print axioms loadHeaders_bad

end WidthPaper.ReductionComplete.FrameLoad

