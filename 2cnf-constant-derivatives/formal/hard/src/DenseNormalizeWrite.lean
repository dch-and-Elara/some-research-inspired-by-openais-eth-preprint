import DenseNormalizeRegisters

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

/-- Emit a tagged key to the reverse accumulator. Each data bit takes
two transitions, and the field delimiter takes one. The source key
bank is empty at the end. -/
abbrev writeKey : Block 1 where
  states := 3
  entry := 0
  action q v :=
    match q.val,v 0 with
    | 0,some _ => some (1, ![.keep,.push true,.keep])
    | 0,none => some (2, ![.keep,.push false,.keep])
    | 1,some bit => some (0, ![.pop,.push bit,.keep])
    | _,_ => none

private theorem step {q q' : Fin 3} {ds out kept : Word} {a b : StackOp} {t : Nat}
    {final : Store 1}
    (h : writeKey.action q (tops (keyStore ds out kept)) = some (q',![a,b,StackOp.keep]))
    (hr : writeKey.Exec q' (keyStore (a.apply ds) (b.apply out) kept) t final) :
    writeKey.Exec q (keyStore ds out kept) (t+1) final := by
  apply Block.Exec.step h
  have e : update (![a,b,StackOp.keep] : Ops 1) (keyStore ds out kept) =
      keyStore (a.apply ds) (b.apply out) kept := by
    funext j
    fin_cases j <;> rfl
  rwa [e]

theorem writeKey_runs (ds out kept : Word) :
    writeKey.Run (keyStore ds out kept) (2*ds.length+2)
      (keyStore [] ((StackLookup.field ds).reverse++out) kept) := by
  induction ds generalizing out with
  | nil => exact step (q' := 2) (a := .keep) (b := .push false) rfl (.done rfl)
  | cons d ds ih =>
    have bit := step (q := 1) (q' := 0) (ds := d::ds) (out := true::out)
      (a := .pop) (b := .push d) rfl (ih (d::true::out))
    have tag := step (q := 0) (q' := 1) (ds := d::ds) (out := out)
      (a := .keep) (b := .push true) rfl bit
    have t : 2*ds.length+2+1+1 = 2*(d::ds).length+2 := by simp; omega
    rw [t] at tag
    simpa only [StackLookup.field,List.reverse_cons,List.append_assoc,List.singleton_append] using tag

def emitKeyAt (src : Bank 12) (o tmp : Bank 12) (a : src ≠ o) (b : src ≠ tmp) (c : o ≠ tmp) :
    Block 12 := StackWire.liftBlock (three src o tmp a b c) writeKey

theorem emitKeyAt_runs (src o tmp : Bank 12) (a : src ≠ o) (b : src ≠ tmp) (c : o ≠ tmp)
    (s : Store 12) :
    (emitKeyAt src o tmp a b c).Run s (2*(s src).length+2)
      (put (put s src []) o ((StackLookup.field (s src)).reverse++s o)) := by
  have h := StackWire.liftRun (three src o tmp a b c) s
     (writeKey_runs (s src) (s o) (s tmp))
  rw [on_three,on_three] at h
  have e : put (put s src (s src)) o (s o) = s := by simp
  rw [e,put_same] at h
  have e₂ : (put (put s src []) o ((StackLookup.field (s src)).reverse++s o)) tmp =
      s tmp := by rw [put_other _ (Ne.symm c), put_other _ (Ne.symm b)]
  rw [← e₂,put_same] at h
  exact h

#print axioms writeKey_runs
#print axioms emitKeyAt_runs

end WidthPaper.ReductionComplete.Normalize

