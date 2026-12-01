import ScheduleGateReader
import DenseUnaryOrder
import FlatNumericRows

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler FinalHard.Blocks StackWire

private def rowRegister (j : Fin 3) : Bank 12 := ![3,4,5] j

abbrev TruthLiteral := Fin 3 × Bool
abbrev TruthRows := List (List TruthLiteral)

def truthRows (tag : Word) (same : Bool) : TruthRows :=
  match tag with
  | [v,false,false] => [[(2,v)]]
  | [true,false] =>
    [[(0,true),(2,true)],[(0,false),(2,false)]]
  | [x,true] =>
    let result := fun a b => if x then a != b else a && b
    if same then
      [[(0,true),(2,result false false)],[(0,false),(2,result true true)]]
    else
      [[(0,true),(1,true),(2,result false false)],
       [(0,true),(1,false),(2,result false true)],
       [(0,false),(1,true),(2,result true false)],
       [(0,false),(1,false),(2,result true true)]]
  | _ => []

def truthRowsNumeric (g : Gate Nat) (out : Nat) : Emitter.RawCNF :=
  (truthRows (gateReadTag g) (gateOperandA g == gateOperandB g)).map
    (List.map fun (j,b) => ((![gateOperandA g,gateOperandB g,out] : Fin 3 → Nat) j,b))

open private WidthPaper.Emitter.rowClauses WidthPaper.Emitter.rows WidthPaper.Emitter.gatePins
  from FunctionalEmitter in
theorem truthRows_exact (g : Gate Nat) (out : Nat) :
    truthRowsNumeric g out = WidthPaper.Emitter.rowClauses g out := by
  cases g with
  | const b => simp [truthRowsNumeric,gateReadTag,gateOperandA,gateOperandB,truthRows,
      WidthPaper.Emitter.rowClauses,WidthPaper.Emitter.rows,WidthPaper.Emitter.gatePins,Gate.eval]
  | not a => simp [truthRowsNumeric,gateReadTag,gateOperandA,gateOperandB,truthRows,WidthPaper.Emitter.rowClauses,
      WidthPaper.Emitter.rows,WidthPaper.Emitter.gatePins,List.eraseDups_cons,Gate.eval]
  | and a b =>
    by_cases h : a = b
    · subst b
      simp [truthRowsNumeric,gateReadTag,gateOperandA,gateOperandB,truthRows,WidthPaper.Emitter.rowClauses,
        WidthPaper.Emitter.rows,WidthPaper.Emitter.gatePins,List.eraseDups_cons,Gate.eval]
    · simp [truthRowsNumeric,gateReadTag,gateOperandA,gateOperandB,truthRows,WidthPaper.Emitter.rowClauses,
        WidthPaper.Emitter.rows,WidthPaper.Emitter.gatePins,List.eraseDups_cons,Gate.eval,h,Ne.symm h]
  | xor a b =>
    by_cases h : a = b
    · subst b
      simp [truthRowsNumeric,gateReadTag,gateOperandA,gateOperandB,truthRows,WidthPaper.Emitter.rowClauses,
        WidthPaper.Emitter.rows,WidthPaper.Emitter.gatePins,List.eraseDups_cons,Gate.eval]
    · simp [truthRowsNumeric,gateReadTag,gateOperandA,gateOperandB,truthRows,WidthPaper.Emitter.rowClauses,
        WidthPaper.Emitter.rows,WidthPaper.Emitter.gatePins,List.eraseDups_cons,Gate.eval,h,Ne.symm h]

def numericLiteralWire (p : Nat × Bool) : Word := p.2::ordinalField p.1
def numericRowWire (p : List (Nat × Bool)) : Word := DenseInput.arityBits p.length++p.flatMap numericLiteralWire
def numericCNFWire (p : Emitter.RawCNF) : Word := p.flatMap numericRowWire

private def pushToRows : Word → Block 12
  | [] => Block.skip
  | b::bits => (changeOne 8 (.push b)).seq (pushToRows bits)

private theorem pushToRows_runs (q : Store 12) (bits : Word) :
    (pushToRows bits).Run q (2*bits.length+1) (put q 8 (bits.reverse++q 8)) := by
  induction bits generalizing q with
  | nil => simpa only [pushToRows,List.length_nil,Nat.mul_zero,Nat.zero_add,
      List.reverse_nil,List.nil_append,put_same] using Block.skip_run q
  | cons b bits ih =>
    let z := put q 8 (b::q 8)
    have a := changeOne_run (8 : Bank 12) (.push b) q
    have j := Block.seq_run a (ih z)
    have t : 2+(2*bits.length+1) = 2*(b::bits).length+1 := by simp; omega
    rw [t] at j
    simpa only [pushToRows,StackOp.apply,z,put_here,put_again,List.reverse_cons,List.append_assoc,
      List.singleton_append] using j

private def outputTruthLiteral (x : TruthLiteral) : Block 12 :=
  (changeOne 8 (.push x.2)).seq ((copyForward (rowRegister x.1) 7 9).seq
    (emitKeyAt 7 8 9 (by decide) (by decide) (by decide)))

private theorem outputTruthLiteral_runs (x : TruthLiteral) (reg : Fin 3 → Nat) (s : Store 12)
    (values : ∀ j, s (rowRegister j) = marks (reg j)) (z₇ : s 7 = []) (z₉ : s 9 = []) :
    (outputTruthLiteral x).Run s (8*reg x.1+6)
      (put s 8 ((numericLiteralWire (reg x.1,x.2)).reverse++s 8)) := by
  let q := put s 8 (x.2::s 8)
  let m := put q 7 (marks (reg x.1))
  have D (j : Fin 3) : rowRegister j ≠ 7 ∧ rowRegister j ≠ 8 ∧ rowRegister j ≠ 9 := by
    fin_cases j <;> decide
  have h := D x.1
  have a := changeOne_run (8 : Bank 12) (.push x.2) s
  have b := copyForward_runs (rowRegister x.1) 7 9 h.1 h.2.2 (by decide) q z₉
  rw [show q (rowRegister x.1) = marks (reg x.1) from (put_other _ h.2.1 _).trans (values _),
    show q 7 = [] from z₇,List.append_nil,marks_len] at b
  have c := emitKeyAt_runs 7 8 9 (by decide) (by decide) (by decide) m
  rw [show m 7 = marks (reg x.1) from put_here ..,show m 8 = x.2::s 8 from rfl,marks_len] at c
  have fmt : put (put m 7 []) 8 ((StackLookup.field (marks (reg x.1))).reverse++x.2::s 8) =
      put s 8 ((numericLiteralWire (reg x.1,x.2)).reverse++s 8) := by
    have clear : put m 7 [] = q := by
      change put (put q 7 _) 7 [] = q
      rw [put_again,← show q 7 = [] from z₇,put_same]
    rw [clear]
    change put (put s 8 (x.2::s 8)) 8 _ = _
    rw [put_again]
    simp only [numericLiteralWire,ordinalField,List.reverse_cons,List.append_assoc,List.singleton_append]
  rw [fmt] at c
  have r := Block.seq_run a (Block.seq_run b c)
  have time : 2+(6*reg x.1+2+(2*reg x.1+2)) = 8*reg x.1+6 := by omega
  rw [time] at r
  exact r

private def outputTruthLiterals (xs : List TruthLiteral) : Block 12 :=
  xs.foldr (fun v k => (outputTruthLiteral v).seq k) Block.skip

private theorem outputTruthLiterals_runs (xs : List TruthLiteral) (reg : Fin 3 → Nat) (s : Store 12)
    (values : ∀ j, s (rowRegister j) = marks (reg j)) (z₇ : s 7 = []) (z₉ : s 9 = [])
    (M : Nat) (cap : ∀ j, reg j ≤ M) :
    ∃ t ≤ (8*M+6)*xs.length+1, (outputTruthLiterals xs).Run s t
      (put s 8 (((xs.map fun (j,b) => (reg j,b)).flatMap numericLiteralWire).reverse++s 8)) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨1,by simp,by simpa [outputTruthLiterals,put_same] using Block.skip_run s⟩
  | cons x xs ih =>
    let z := put s 8 ((numericLiteralWire (reg x.1,x.2)).reverse++s 8)
    have one := outputTruthLiteral_runs x reg s values z₇ z₉
    have vs (j : Fin 3) : z (rowRegister j) = marks (reg j) := by fin_cases j <;> exact values _
    obtain ⟨t,ht,rest⟩ := ih z vs z₇ z₉
    have h := Block.seq_run one rest
    refine ⟨8*reg x.1+6+t,?_,?_⟩
    · have r := cap x.1
      simp only [List.length_cons,Nat.mul_succ]
      omega
    · rcases x with ⟨j,b⟩
      simpa only [outputTruthLiterals,List.foldr_cons,z,put_here,put_again,List.map_cons,List.flatMap_cons,
        List.reverse_append,List.append_assoc] using h

def writeTruthRows (rs : TruthRows) : Block 12 :=
  rs.foldr (fun row rest =>
    ((pushToRows (DenseInput.arityBits row.length)).seq (outputTruthLiterals row)).seq rest) Block.skip

theorem writeTruthRows_runs (rs : TruthRows) (reg : Fin 3 → Nat) (s : Store 12)
    (values : ∀ j, s (rowRegister j) = marks (reg j)) (z₇ : s 7 = []) (z₉ : s 9 = [])
    (M : Nat) (cap : ∀ j, reg j ≤ M) (short : ∀ row ∈ rs, row.length ≤ 3) :
    ∃ t ≤ (24*M+25)*rs.length+1,
      (writeTruthRows rs).Run s t
        (put s 8 ((numericCNFWire (rs.map (List.map fun (j,b) => (reg j,b)))).reverse++s 8)) := by
  induction rs generalizing s with
  | nil =>
    exact ⟨1,by simp,by simpa [writeTruthRows,numericCNFWire,put_same] using Block.skip_run s⟩
  | cons row rs ih =>
    let h := DenseInput.arityBits row.length
    let m := put s 8 (h.reverse++s 8)
    let rowWord := numericRowWire (row.map fun (j,b) => (reg j,b))
    let q := put s 8 (rowWord.reverse++s 8)
    have first := pushToRows_runs s h
    have pass (p : Word) (j : Fin 3) : put s 8 p (rowRegister j) = marks (reg j) := by fin_cases j <;> exact values _
    obtain ⟨a,ha,second⟩ := outputTruthLiterals_runs row reg m (pass _)
      z₇ z₉ M cap
    have out : put m 8 (((row.map fun (j,b) => (reg j,b)).flatMap numericLiteralWire).reverse++m 8) = q := by
      simp only [m,q,rowWord,numericRowWire,List.length_map,List.reverse_append,put_here,put_again,List.append_assoc,h]
    rw [out] at second
    obtain ⟨b,hb,rest⟩ := ih q (pass _) z₇ z₉ (fun row hr => short row (List.mem_cons_of_mem _ hr))
    have cost : a ≤ (8*M+6)*3+1 := ha.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (short row List.mem_cons_self)) 1)
    have hw : h.length = 2 := rfl
    have all := Block.seq_run (Block.seq_run first second) rest
    refine ⟨2*h.length+1+a+b,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ,hw]
      have norm : (8*M+6)*3 = 24*M+18 := by omega
      rw [norm] at cost
      omega
    · simpa only [writeTruthRows,List.foldr_cons,numericCNFWire,List.map_cons,List.flatMap_cons,
        List.reverse_append,q,put_here,put_again,List.append_assoc,rowWord] using all

#print axioms truthRows_exact
#print axioms writeTruthRows_runs

end WidthPaper.ReductionComplete.Normalize
