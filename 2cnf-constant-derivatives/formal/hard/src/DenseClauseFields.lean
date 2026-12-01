import DenseStackPlacement
import DenseInputStream

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

/-- Read the tag/data pairs of a key into bank 2 in reverse order.
The caller controls the sign and the clause boundary separately. -/
abbrev readKey : Block 1 where
  states := 3
  entry := 0
  action q v :=
    match q.val, v 0 with
    | 0, some true => some (1, ![.pop,.keep,.keep])
    | 0, some false => some (2, ![.pop,.keep,.keep])
    | 1, some bit => some (0, ![.pop,.keep,.push bit])
    | _,_ => none

def keyStore (w saved rev : Word) : Store 1 := ![w,saved,rev]

private theorem key_step {q q' : Fin 3} {i saved rev : Word} {a c : StackOp}
    {t : Nat} {out : Store 1}
    (h : readKey.action q (tops (keyStore i saved rev)) = some (q', ![a,StackOp.keep,c]))
    (later : readKey.Exec q' (keyStore (a.apply i) saved (c.apply rev)) t out) :
    readKey.Exec q (keyStore i saved rev) (t+1) out := by
  apply Block.Exec.step h
  have eq : update (![a,StackOp.keep,c] : Ops 1) (keyStore i saved rev) =
      keyStore (a.apply i) saved (c.apply rev) := by
    funext j
    fin_cases j <;> rfl
  rwa [eq]

theorem readKey_runs (ds rest saved rev : Word) :
    readKey.Run (keyStore (StackLookup.field ds ++ rest) saved rev) (2*ds.length+2)
      (keyStore rest saved (ds.reverse++rev)) := by
  induction ds generalizing rev with
  | nil =>
    exact key_step (q' := 2) (a := .pop) (c := .keep) rfl (.done (by cases rest <;> rfl))
  | cons d ds ih =>
    have h₁ := key_step (q := 1) (q' := 0) (i := d::(StackLookup.field ds++rest)) (rev := rev)
      (a := .pop) (c := .push d) rfl (ih (d::rev))
    have h₂ := key_step (q := 0) (q' := 1) (i := true::d::(StackLookup.field ds++rest))
      (a := .pop) (c := .keep) rfl h₁
    have t : 2*ds.length+2+1+1 = 2*(d::ds).length+2 := by simp; omega
    rw [t] at h₂
    simpa only [StackLookup.field,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append] using h₂

/-- The clause record's two leading bits give one of exactly four arities.
The machine consumes these bits and puts the code on two control banks. -/
abbrev arityHeader : Block 1 :=
  (Block.atom fun v j => if j = 0 then .pop else if j = 1 then .push ((v 0).getD false) else .keep).seq
  (Block.atom fun v j => if j = 0 then .pop else if j = 2 then .push ((v 0).getD false) else .keep)

theorem arityHeader_runs (lo hi : Bool) (tail lc hc : Word) :
    arityHeader.Run (keyStore (lo::hi::tail) lc hc) 4 (keyStore tail (lo::lc) (hi::hc)) := by
  have h₁ := Block.atom_run (k:=1)
    (fun v j => if j = 0 then .pop else if j = 1 then .push ((v 0).getD false) else .keep)
    (keyStore (lo::hi::tail) lc hc)
  have h₂ := Block.atom_run (k:=1)
    (fun v j => if j = 0 then .pop else if j = 2 then .push ((v 0).getD false) else .keep)
    (keyStore (hi::tail) (lo::lc) hc)
  change (Block.atom (k:=1) fun v j => if j = 0 then .pop else if j = 1 then
    .push ((v 0).getD false) else .keep).Run _ 2
    (update (fun j => if j = 0 then .pop else if j = 1 then .push lo else .keep)
      (keyStore (lo::hi::tail) lc hc)) at h₁
  change (Block.atom (k:=1) fun v j => if j = 0 then .pop else if j = 2 then
    .push ((v 0).getD false) else .keep).Run _ 2
    (update (fun j => if j = 0 then .pop else if j = 2 then .push hi else .keep)
      (keyStore (hi::tail) (lo::lc) hc)) at h₂
  have e₁ : update (fun j => if j = 0 then .pop else if j = 1 then .push lo else .keep)
        (keyStore (lo::hi::tail) lc hc) = keyStore (hi::tail) (lo::lc) hc := by
    funext j
    fin_cases j <;> rfl
  have e₂ : update (fun j => if j = 0 then .pop else if j = 2 then .push hi else .keep)
        (keyStore (hi::tail) (lo::lc) hc) = keyStore tail (lo::lc) (hi::hc) := by
    funext j
    fin_cases j <;> rfl
  exact Block.seq_run (e₁ ▸ h₁) (e₂ ▸ h₂)

#print axioms readKey_runs
#print axioms arityHeader_runs

end WidthPaper.ReductionComplete.Normalize

