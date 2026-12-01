import AddressRowHit
import AddressCountRows
import AddressKeyStream

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def hitStreamBase (out parked : Word) : Store 12 := fun j =>
  if j = 9 then out else if j = 13 then parked else []

def hitStreamState (input out : Word) (target : RankedLiteral) : Store 12 :=
  rowHitState (hitStreamBase out []) input target false

private def storeHit (v : Tops 12) (j : Bank 12) : StackOp :=
  if j = 9 then .push ((v 2).getD false) else .keep

private def recordHit : Block 12 :=
  (Block.atom storeHit).seq ((changeOne 2 .pop).seq (changeOne 2 (.push false)))

private theorem recordHit_runs (tail out : Word) (target : RankedLiteral) (found : Bool) :
    recordHit.Run (rowHitState (hitStreamBase out []) tail target found) 6
      (hitStreamState tail (found::out) target) := by
  let s := rowHitState (hitStreamBase out []) tail target found
  let p := put s 9 (found::out)
  let q := put p 2 []
  have push : (Block.atom storeHit).Run s 2 p := by
    have state : update (storeHit (tops s)) s = p := by
      funext j
      fin_cases j <;> rfl
    rw [← state]
    exact Block.atom_run storeHit s
  have pop : (changeOne 2 .pop).Run p 2 q := changeOne_run 2 .pop p
  have set := changeOne_run (2 : Bank 12) (.push false) q
  have final : put q 2 (StackOp.apply (.push false) (q 2)) = hitStreamState tail (found::out) target := by
    funext j
    fin_cases j <;> rfl
  rw [final] at set
  exact Block.seq_run push (Block.seq_run pop set)

private def scanTaggedHit : Block 12 :=
  (readTagAt 0 1 7 (by decide) (by decide) (by decide)).seq
    ((move 0 13).seq ((move 7 0).seq
      (queryAddressRow.seq ((clear 0).seq ((move 13 0).seq recordHit)))))

private theorem scanTaggedHit_runs (c : List RankedLiteral) (width : Nat) (tail out : Word)
    (target : RankedLiteral) :
    let w := paddedRowKey width c
    ∃ t ≤ 68*w.length+6*tail.length+15,
      scanTaggedHit.Run (hitStreamState (StackLookup.field w++tail) out target) t
        (hitStreamState tail (decide (target ∈ c)::out) target) := by
  dsimp only
  let w := paddedRowKey width c
  let s := hitStreamState (StackLookup.field w++tail) out target
  let m := put (hitStreamState tail out target) 7 w.reverse
  let p := put (put m 0 []) 13 tail.reverse
  let b := hitStreamBase out tail.reverse
  let q := rowHitState b w target false
  have read := readTagAt_runs 0 1 7 (by decide) (by decide) (by decide) s w tail rfl
  rw [show s 7 = [] from rfl,List.append_nil] at read
  have fmt : put (put s 0 tail) 7 w.reverse = m := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at read
  have park := move_run (k:=12) 0 13 (by decide) m
  rw [show m 0 = tail from rfl,show m 13 = [] from rfl,List.append_nil] at park
  have moveRow := move_run (k:=12) 7 0 (by decide) p
  rw [show p 7 = w.reverse from rfl,show p 0 = [] from rfl,List.length_reverse,List.reverse_reverse,
    List.append_nil] at moveRow
  have parsed : put (put p 7 []) 0 w = q := by
    funext j
    fin_cases j <;> rfl
  rw [parsed] at moveRow
  obtain ⟨u,hu,query⟩ := queryAddressRow_runs b c target width
  let rest := false::List.replicate (width-(rowKeyBits c).length) false
  let found := decide (target ∈ c)
  let r := rowHitState b rest target found
  let t := put r 0 []
  have erase := clear_run (k:=12) 0 r
  rw [show r 0 = rest from rfl] at erase
  have restore := move_run (k:=12) 13 0 (by decide) t
  rw [show t 13 = tail.reverse from rfl,show t 0 = [] from rfl,
    List.length_reverse,List.reverse_reverse,List.append_nil] at restore
  have done : put (put t 13 []) 0 tail = rowHitState (hitStreamBase out []) tail target found := by
    funext j
    fin_cases j <;> rfl
  rw [done] at restore
  have h : rest.length ≤ w.length := by
    simp only [rest,w,paddedRowKey,rowKeyBits,List.length_cons,List.length_append,
      List.length_replicate]
    omega
  have exec := Block.seq_run read (Block.seq_run park (Block.seq_run moveRow
    (Block.seq_run query (Block.seq_run erase (Block.seq_run restore (recordHit_runs tail out target found))))))
  refine ⟨_,?_,exec⟩
  change u ≤ 60*w.length+3 at hu
  change _ ≤ 68*w.length+6*tail.length+15
  omega

def addressMembershipScan : Block 12 := Block.loop (nonempty 0) scanTaggedHit

theorem addressMembershipScan_runs (rows : List (List RankedLiteral)) (width U : Nat)
    (out : Word) (target : RankedLiteral) (size : (codedRowsWord width rows).length ≤ U) :
    ∃ t ≤ (74*U+16)*rows.length+1,
      addressMembershipScan.Run (hitStreamState (codedRowsWord width rows) out target) t
        (hitStreamState [] ((rows.map (fun c => decide (target ∈ c))).reverse++out) target) := by
  induction rows generalizing out with
  | nil =>
    simpa only [List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
      using (show ∃ t ≤ 1, addressMembershipScan.Run (hitStreamState [] out target) t
        (hitStreamState [] out target) from ⟨1,le_rfl,Block.loop_done rfl⟩)
  | cons c cs ih =>
    let row := paddedRowKey width c
    let tail := codedRowsWord width cs
    have size' : 2*row.length+1+tail.length ≤ U := by
      rw [show codedRowsWord width (c::cs) = StackLookup.field row++tail from rfl,
        List.length_append,field_length] at size
      exact size
    obtain ⟨a,ha,first⟩ := scanTaggedHit_runs c width tail out target
    obtain ⟨b,hb,rest⟩ := ih (decide (target ∈ c)::out) (by change tail.length ≤ U; omega)
    have doMore : nonempty 0 (tops (hitStreamState (StackLookup.field row++tail) out target)) = true := rfl
    have run := Block.loop_step doMore first rest
    refine ⟨a+b+1,?_,?_⟩
    · change a ≤ 68*row.length+6*tail.length+15 at ha
      change _ ≤ (74*U+16)*((cs.length)+1)+1
      rw [Nat.mul_succ (74*U+16) cs.length]
      omega
    · simpa only [codedRowsWord,List.flatMap_cons,List.map_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append] using run

#print axioms addressMembershipScan_runs

end WidthPaper.ReductionComplete.Normalize

