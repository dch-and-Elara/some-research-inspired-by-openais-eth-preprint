import DensePrimitiveBlock
import DensePhysicalCopy

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.StackWire

open FinalHard.Blocks

def retainBanks (m : Machine) : Bank m.work ↪ Bank (m.work+2) :=
  ⟨fun j => ⟨j.val,by have h := j.isLt; omega⟩,fun _ _ h => Fin.ext (congrArg (fun q : Bank (m.work+2) => q.val) h)⟩

def savedBank (m : Machine) : Bank (m.work+2) := ⟨m.work+2,by omega⟩
def copyScratch (m : Machine) : Bank (m.work+2) := ⟨m.work+3,by omega⟩

/-- Inside one primitive machine, retain the original input on a bank
separate from all the banks used by the invoked transition table. -/
def retainInput (m : Machine) : Block (m.work+2) :=
  (copyForward 0 (savedBank m) (copyScratch m)).seq
    (liftBlock (retainBanks m) (asBlock m))

theorem retainInput_runs {m : Machine} {input output : Word} {t : Nat}
    (h : m.Runs (m.initial input) t output) :
    ∃ z, (retainInput m).Run ((retainInput m).machine.initial input).stack
      (6*input.length+2+t) z ∧ z 1 = output ∧ z (savedBank m) = input := by
  let q := (retainInput m).machine.initial input
  let owned := savedBank m
  let hold := copyScratch m
  let f := retainBanks m
  let keep := put q.stack owned input
  have a : (0 : Bank (m.work+2)) ≠ owned := by
    intro e
    have e' := congrArg Fin.val e
    change 0 = m.work+2 at e'
    omega
  have b : (0 : Bank (m.work+2)) ≠ hold := by
    intro e
    have e' := congrArg Fin.val e
    change 0 = m.work+3 at e'
    omega
  have c : owned ≠ hold := by
    intro e
    have e' := congrArg Fin.val e
    change m.work+2 = m.work+3 at e'
    omega
  have input0 : q.stack 0 = input := rfl
  have empty (i : Bank (m.work+2)) (hne : i ≠ 0) : q.stack i = [] := by
    have e : i.val ≠ 0 := fun hv => hne (Fin.ext hv)
    change (if i.val = 0 then input else []) = []
    rw [if_neg e]
  have cp := copyForward_runs 0 owned hold a b c q.stack (empty hold (Ne.symm b))
  rw [input0,empty owned (Ne.symm a),List.append_nil] at cp
  obtain ⟨z,hr,hz,preserve⟩ := primitive_on_banks f keep h
  have fit : liftStore f keep (m.initial input).stack = keep := by
    funext j
    cases loc : location f j with
    | none => simp [liftStore,loc]
    | some i =>
      have e := location_some f loc
      rw [← e,liftStore_at]
      have ne : f i ≠ owned := by
        intro hq
        have qv := congrArg Fin.val hq
        have dir := i.isLt
        change i.val = m.work+2 at qv
        omega
      change (m.initial input).stack i = put q.stack owned input (f i)
      rw [put_other _ ne]
      rfl
  rw [fit] at hr
  have saved : z owned = input := by
    rw [preserve owned (fun i e => by
      have qv := congrArg Fin.val e
      have dir := i.isLt
      change i.val = m.work+2 at qv
      omega)]
    exact put_here ..
  exact ⟨z,Block.seq_run cp hr,hz,saved⟩

#print axioms retainInput_runs

end WidthPaper.ReductionComplete.StackWire

