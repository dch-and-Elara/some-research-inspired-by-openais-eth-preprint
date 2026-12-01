import ScheduleTriangleIDs
import ScheduleTruthRows

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def numericCross (anchor : Nat) (p : Nat × Bool) : List (Nat × Bool) :=
  [(3*p.1+(if p.2 then 1 else 0),true),(anchor,true)]

def crossStore (wire out : Word) (anchor : Nat) : Store 12 :=
  fun j => if j = 0 then wire else if j = 4 then marks anchor else if j = 8 then out else []

private def crossRow : TruthRows := [[(0,true),(1,true)]]

def emitCrossLiteral : Block 12 :=
  (loadLiteralAt 2 3).seq (triangleSite.seq
    ((writeTruthRows crossRow).seq ((clear 3).seq (changeOne 2 .pop))))

/-- Read a literal directly from the numeric truth-row stream and write its
cross-edge. The clause-side anchor is held in bank 4 and preserved. -/
theorem emitCrossLiteral_runs (p : Nat × Bool) (tail out : Word) (anchor : Nat) :
    ∃ t ≤ 98*p.1+24*anchor+76,
      emitCrossLiteral.Run (crossStore (numericLiteralWire p++tail) out anchor) t
        (crossStore tail ((numericRowWire (numericCross anchor p)).reverse++out) anchor) := by
  let n := p.1
  let b := p.2
  let i := 3*n+(if b then 1 else 0)
  let s := crossStore (numericLiteralWire p++tail) out anchor
  let a := put (put (put s 0 tail) 2 [b]) 3 (marks n)
  let c := put a 3 (marks i)
  let new := (numericRowWire (numericCross anchor p)).reverse++out
  let d := put c 8 new
  let e := put d 3 []
  have A := loadLiteralAt_runs (2 : Bank 12) 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) s b (marks n) tail rfl rfl
  have A' : (loadLiteralAt 2 3).Run s (5*n+5) a := by
    simpa only [show s 2 = [] from rfl,show s 3 = [] from rfl,List.append_nil,marks_len] using A
  obtain ⟨u,hu,B⟩ := triangleSite_runs a n b rfl rfl rfl rfl rfl
  let reg := (![i,anchor,0] : Fin 3 → Nat)
  have cap (j : Fin 3) : reg j ≤ i+anchor := by
    fin_cases j
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
    · exact Nat.zero_le _
  obtain ⟨v,hv,C⟩ := writeTruthRows_runs crossRow reg c
    (by intro j; fin_cases j <;> rfl) rfl rfl (i+anchor) cap (by decide)
  have C' : (writeTruthRows crossRow).Run c v d := by
    simpa only [crossRow,List.map_cons,List.map_nil,numericCNFWire,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,show c 8 = out from rfl,d,new,numericCross,reg,i,n,b] using C
  have D := clear_run (3 : Bank 12) d
  rw [show d 3 = marks i from rfl,marks_len] at D
  have E := changeOne_run (2 : Bank 12) .pop e
  have out' : put e 2 (StackOp.apply .pop (e 2)) = crossStore tail new anchor := by
    funext j
    fin_cases j <;> rfl
  rw [out'] at E
  have all := Block.seq_run A' (Block.seq_run B (Block.seq_run C' (Block.seq_run D E)))
  change v ≤ (24*(i+anchor)+25)*1+1 at hv
  have carry : i ≤ 3*n+1 := by dsimp only [i]; split <;> omega
  exact ⟨_,by change _ ≤ 98*n+24*anchor+76; omega,all⟩

def emitCrossLiterals (n : Nat) : Block 12 :=
  (List.replicate n ()).foldr (fun _ next => emitCrossLiteral.seq next) Block.skip

theorem emitCrossLiterals_runs (ls : List (Nat × Bool)) (tail out : Word) (anchor M : Nat)
    (bounded : ∀ p ∈ ls, p.1 ≤ M) (atAnchor : anchor ≤ M) :
    ∃ t ≤ (122*M+76)*ls.length+1,
      (emitCrossLiterals ls.length).Run (crossStore (ls.flatMap numericLiteralWire++tail) out anchor) t
        (crossStore tail ((numericCNFWire (ls.map (numericCross anchor))).reverse++out) anchor) := by
  induction ls generalizing out with
  | nil => simpa only [emitCrossLiterals,List.length_nil,List.replicate_zero,List.foldr_nil,
      List.flatMap_nil,List.nil_append,List.map_nil,numericCNFWire,List.reverse_nil,Nat.mul_zero,Nat.zero_add] using
        (show ∃ t ≤ 1, Block.skip.Run (crossStore tail out anchor) t (crossStore tail out anchor)
            from ⟨1,le_rfl,Block.skip_run _⟩)
  | cons x xs ih =>
    obtain ⟨u,hu,A⟩ := emitCrossLiteral_runs x (xs.flatMap numericLiteralWire++tail) out anchor
    obtain ⟨v,hv,B⟩ := ih ((numericRowWire (numericCross anchor x)).reverse++out)
      (fun p hp => bounded p (List.mem_cons_of_mem _ hp))
    have hcap := bounded x List.mem_cons_self
    have all := Block.seq_run A B
    refine ⟨u+v,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · simpa only [emitCrossLiterals,List.length_cons,List.replicate_succ,List.foldr_cons,
        List.flatMap_cons,List.append_assoc,List.map_cons,numericCNFWire,List.reverse_append] using all

#print axioms emitCrossLiteral_runs
#print axioms emitCrossLiterals_runs

end WidthPaper.ReductionComplete.Normalize

