import RowSchedule
import ActualInputNumbering

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

/-- Signed raw pairs in one canonical gate row after its wires have been numbered.
The gate output is a separate index, so the raw list and this finset agree as clauses. -/
def numberedRow {W : Type} [DecidableEq W] (f : W → Nat)
    (g : Gate W) (r : GateRow g) (out : Nat) : Finset (Nat × Bool) :=
  insert (out,g.eval (rowInput g r))
    (univ.image fun w : {w // w ∈ g.scope} => (f w.val,!r w))

private theorem row_image_scope {W : Type} [DecidableEq W] (f : W → Nat)
    (g : Gate W) (r : GateRow g) :
    (univ.image fun w : {w // w ∈ g.scope} => (f w.val,!r w)) =
      g.scope.image (fun w => (f w,!rowInput g r w)) := by
  ext l
  constructor
  · intro hl
    obtain ⟨w,_,rfl⟩ := mem_image.mp hl
    exact mem_image.mpr ⟨w.val,w.property,by simp [rowInput,w.property]⟩
  · intro hl
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hl
    exact mem_image.mpr ⟨⟨w,hw⟩,mem_univ _,by simp [rowInput,hw]⟩

open private WidthPaper.Emitter.gatePins WidthPaper.Emitter.rows WidthPaper.Emitter.rowClauses
  from FunctionalEmitter in
set_option linter.unusedSimpArgs false in
/-- The gate rows emitted into the actual numerical list use the same
false/true bit order as the typed row key. This includes repeated operands. -/
theorem actual_gate_row {W : Type} [DecidableEq W] (f : W → Nat) (hf : Function.Injective f)
    (g : Gate W) (r : GateRow g) (out : Nat) :
    ((WidthPaper.Emitter.rowClauses (Emitter.numberGate f g) out)[rowRank g r]?).map List.toFinset =
      some (numberedRow f g r out) := by
  rw [numberedRow,row_image_scope]
  cases g with
  | const c =>
    simp [WidthPaper.Emitter.rowClauses,WidthPaper.Emitter.gatePins,WidthPaper.Emitter.rows,Emitter.numberGate,Gate.eval,Gate.scope,rowRank]
  | not a =>
    generalize he : rowInput (.not a) r a = v
    cases v <;>
      simp [WidthPaper.Emitter.rowClauses,WidthPaper.Emitter.gatePins,WidthPaper.Emitter.rows,Emitter.numberGate,Gate.eval,Gate.scope,
        rowRank,bitRank,he,List.eraseDups_cons] <;> (ext l; simp only [mem_insert,mem_singleton]; tauto)
  | and a b =>
    by_cases h : a = b
    · subst b
      generalize he : rowInput (.and a a) r a = v
      cases v <;>
        simp [WidthPaper.Emitter.rowClauses,WidthPaper.Emitter.gatePins,WidthPaper.Emitter.rows,Emitter.numberGate,Gate.eval,Gate.scope,
          rowRank,binaryRank,bitRank,he,List.eraseDups_cons] <;> (ext l; simp only [mem_insert,mem_singleton]; tauto)
    · have hn : f a ≠ f b := fun e => h (hf e)
      generalize ha : rowInput (.and a b) r a = u
      generalize hb : rowInput (.and a b) r b = v
      have hn' : f b ≠ f a := Ne.symm hn
      cases u <;> cases v <;>
        simp [WidthPaper.Emitter.rowClauses,WidthPaper.Emitter.gatePins,WidthPaper.Emitter.rows,Emitter.numberGate,Gate.eval,Gate.scope,
          rowRank,binaryRank,bitRank,h,hn,hn',ha,hb,List.eraseDups_cons] <;> (ext l; simp only [mem_insert,mem_singleton]; tauto)
  | xor a b =>
    by_cases h : a = b
    · subst b
      generalize he : rowInput (.xor a a) r a = v
      cases v <;>
        simp [WidthPaper.Emitter.rowClauses,WidthPaper.Emitter.gatePins,WidthPaper.Emitter.rows,Emitter.numberGate,Gate.eval,Gate.scope,
          rowRank,binaryRank,bitRank,he,List.eraseDups_cons] <;> (ext l; simp only [mem_insert,mem_singleton]; tauto)
    · have hn : f a ≠ f b := fun e => h (hf e)
      generalize ha : rowInput (.xor a b) r a = u
      generalize hb : rowInput (.xor a b) r b = v
      have hn' : f b ≠ f a := Ne.symm hn
      cases u <;> cases v <;>
        simp [WidthPaper.Emitter.rowClauses,WidthPaper.Emitter.gatePins,WidthPaper.Emitter.rows,Emitter.numberGate,Gate.eval,Gate.scope,
          rowRank,binaryRank,bitRank,h,hn,hn',ha,hb,List.eraseDups_cons] <;> (ext l; simp only [mem_insert,mem_singleton]; tauto)

open private WidthPaper.Emitter.gatePins WidthPaper.Emitter.rows WidthPaper.Emitter.rowClauses
  from FunctionalEmitter in
theorem scheduled_numbered_row {I : Type} [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ x, rank x < m)
    (j : Fin c.table.length) (r : GateRow (c.gates j)) :
    let net := Emitter.numberSchedule rank m (c.result,c.table)
    let op := net.gates[j.val]'(by simp [net,Emitter.numberSchedule])
    ((WidthPaper.Emitter.rowClauses op (m+j.val))[rowRank (c.gates j) r]?).map List.toFinset =
      some ((CNFCompiler.rowClause j (c.gates j) r).image (fun l => (typedNumber rank m l.1,l.2))) := by
  classical
  dsimp only
  rw [scheduled_checked_gate]
  have hi : Function.Injective (typedNumber rank m ∘ liftWire j) := by
    apply (typedNumber_injective rank m hr hm).comp
    intro a b h
    cases a <;> cases b <;> simp [liftWire,Fin.ext_iff] at h ⊢ <;> exact h
  rw [actual_gate_row _ hi]
  simp only [numberedRow,CNFCompiler.rowClause,image_insert,image_image,typedNumber,Function.comp_def]
  rfl

#print axioms actual_gate_row
#print axioms scheduled_numbered_row

end WidthPaper.FinalEmitter
