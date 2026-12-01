import RawWire
import ReadTwoStackWrite

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false

/-- A pending-clause record keeps the original clause, plus its ordered
zero, one or two identifier fields. This wire is intended for the
physical scheduler's scans. -/
def clauseRecord (c : NumClause) : Word :=
  StackLookup.field (keysOf [c] |>.flatMap StackLookup.field) ++
    StackLookup.field (c.flatMap fun l => l.1 :: StackLookup.field l.2)

def pendingWord (cs : List NumClause) : Word := cs.flatMap clauseRecord

/-- Exact cursor measure already proved to decrease for the inherited
schedule. The numeric mirror therefore needs only a linear iteration
counter even if identifiers occupy many bits. -/
theorem schedule_numeric_length (x : Raw2CNF) :
    (compileNumeric (x.clauses.map (List.map recordOf))).length ≤ 9*x.word.length+3 := by
  rw [compileNumeric_exact]
  exact rawEncodedEvents_length x

private theorem field_length (bs : Word) : (StackLookup.field bs).length = 2*bs.length+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [StackLookup.field,ih]; omega

private theorem flatMap_length_map_le (x : Raw2CNF) :
    ((x.clauses.map (List.map recordOf)).flatMap clauseRecord).length ≤ 8*x.word.length := by
  have h (cs : List (Clause x.n)) :
      ((cs.map (List.map recordOf)).flatMap clauseRecord).length ≤
        8*(cs.flatMap (listWord literalWord)).length := by
    have hcl (c : Clause x.n) : (clauseRecord (c.map recordOf)).length ≤ 8*(listWord literalWord c).length := by
      have hc : ((c.map recordOf).flatMap fun l => l.1 :: StackLookup.field l.2).length =
          (c.flatMap literalWord).length := by
        induction c with
        | nil => rfl
        | cons l c ih =>
          simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,
            recordOf,field_length,literalWord,natWord,StackRawKeys.key,StackHeader.payload,
            List.length_replicate,List.length_nil] at *
          omega
      have hk : ((keysOf [c.map recordOf]).flatMap StackLookup.field).length ≤
          (c.flatMap literalWord).length := by
        induction c with
        | nil => exact Nat.zero_le _
        | cons l c ih =>
          simp only [keysOf,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_map,
            Function.comp_def,recordOf,List.length_append,field_length,literalWord,natWord,
            StackRawKeys.key,StackHeader.payload,List.length_replicate,List.length_cons,List.length_nil] at *
          omega
      have pos : 1 ≤ (natWord c.length).length := by
        simp only [natWord,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
        omega
      simp only [clauseRecord,listWord,List.length_append,field_length]
      omega
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have e := hcl c
      simp only [List.map_cons,List.flatMap_cons,List.length_append]
      omega
  have hw : (x.clauses.flatMap (listWord literalWord)).length ≤ x.word.length := by
    simp only [Raw2CNF.word,listWord,List.length_append]
    omega
  exact (h x.clauses).trans (Nat.mul_le_mul_left _ hw)

theorem pendingWord_linear (x : Raw2CNF) :
    (pendingWord (x.clauses.map (List.map recordOf))).length ≤ 8*x.word.length :=
  flatMap_length_map_le x

#print axioms schedule_numeric_length
#print axioms pendingWord_linear
end WidthPaper.ReadTwo.Complete
