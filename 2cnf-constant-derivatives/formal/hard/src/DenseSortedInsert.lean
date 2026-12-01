import DenseInsertCompare
import DenseNormalizeWrite

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

def insertUnique (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a::as => if a < x then a::insertUnique x as else if x < a then x::a::as else a::as

def numericKeys (xs : List Nat) : Word := xs.flatMap (StackLookup.field ∘ StackHeader.payload)

private abbrev popHead : Block 12 :=
  (readTagAt 0 2 7 (by decide) (by decide) (by decide)).seq (move 7 4)

private abbrev emitHead : Block 12 :=
  emitKeyAt 4 13 2 (by decide) (by decide) (by decide)
abbrev emitQuery : Block 12 :=
  emitKeyAt 3 13 2 (by decide) (by decide) (by decide)

private def headLess (v : Tops 12) : Bool := v 11 == some true
private def queryLess (v : Tops 12) : Bool := v 12 == some true
def live (v : Tops 12) : Bool := (v 0).isSome && (v 3).isSome

private abbrev choose : Block 12 := Block.test headLess emitHead
  ((Block.test queryLess emitQuery (clear 3)).seq emitHead)

abbrev insertStep : Block 12 :=
  popHead.seq (compareKeys.seq (splitOrderFlags.seq (choose.seq
    ((clear 11).seq (clear 12)))))

def insertLoaded : Block 12 :=
  (Block.loop live insertStep).seq ((Block.test (nonempty 3) emitQuery Block.skip).seq (move 13 0))

def insertStore (outside : Store 12) (pending query head rev : Word) : Store 12 := fun j =>
  if j.val = 0 then pending else if j.val = 3 then query else if j.val = 4 then head
  else if j.val = 13 then rev else if j.val ∈ ([7,10,11,12] : List Nat) then [] else outside j

private theorem popHead_runs (outside : Store 12) (query rev : Word) (a : Nat) (as : List Nat) :
    popHead.Run (insertStore outside (numericKeys (a::as)) query [] rev)
      (5*(StackHeader.payload a).length+3)
      (insertStore outside (numericKeys as) query (StackHeader.payload a) rev) := by
  let d := StackHeader.payload a
  let s := insertStore outside (numericKeys (a::as)) query [] rev
  have h := readTagAt_runs 0 2 7 (by decide) (by decide) (by decide) s d (numericKeys as) rfl
  let m := put (put s 0 (numericKeys as)) 7 d.reverse
  have h' : (readTagAt 0 2 7 (by decide) (by decide) (by decide)).Run s (2*d.length+2) m := by
    simpa only [m,show s 7 = [] from rfl,List.append_nil] using h
  have mv := move_run (k:=12) 7 4 (by decide) m
  simp only [m,put_here,List.length_reverse,List.reverse_reverse,
    put_other _ (by decide : (4 : Bank 12) ≠ 7),put_other _ (by decide : (4 : Bank 12) ≠ 0),
    show s 4 = [] from rfl,List.append_nil] at mv
  have e : put (put m 7 []) 4 d = insertStore outside (numericKeys as) query d rev := by
    funext j
    fin_cases j <;> rfl
  have mv' : (move (k:=12) 7 4).Run m (3*d.length+1)
      (insertStore outside (numericKeys as) query d rev) := by
    rw [← e]
    exact mv
  have run := Block.seq_run h' mv'
  have time : 2*d.length+2+(3*d.length+1) = 5*d.length+3 := by omega
  rwa [time] at run

private theorem clearFlags (s : Store 12) (a b : Bool) :
    ((clear 11).seq (clear 12) : Block 12).Run (put (put s 12 [b]) 11 [a]) 8
      (put (put s 11 []) 12 []) := by
  let start := put (put s 12 [b]) 11 [a]
  let mid := put start 11 []
  have rd : (clear (k:=12) 11).Run start 4 mid := clear_run 11 start
  have todo : mid 12 = [b] := rfl
  have out := clear_run (k:=12) 12 mid
  rw [todo] at out
  have view : put mid 12 [] = put (put s 11 []) 12 [] := by
    funext j
    fin_cases j <;> rfl
  rw [view] at out
  exact Block.seq_run rd out

/-- Verify a full compare/insert step with its exact outgoing banks. -/
theorem insertStep_runs (outside : Store 12) (key entry : Nat) (rest : List Nat) (acc : Word) :
    ∃ t ≤ 3*(StackHeader.payload key).length+11*(StackHeader.payload entry).length+26,
      insertStep.Run
        (insertStore outside (numericKeys (entry::rest)) (StackHeader.payload key) [] acc) t
        (let prior := (StackLookup.field (StackHeader.payload entry)).reverse
         let own := (StackLookup.field (StackHeader.payload key)).reverse
         if entry < key then
           insertStore outside (numericKeys rest) (StackHeader.payload key) [] (prior++acc)
         else
           insertStore outside (numericKeys rest) [] []
             (prior ++ (if key < entry then own++acc else acc))) := by
  let a := StackHeader.payload key
  let b := StackHeader.payload entry
  let s := insertStore outside (numericKeys rest) a b acc
  let q := decide (key < entry)
  let p := decide (entry < key)
  have read := popHead_runs outside a acc entry rest
  obtain ⟨t,ht,comp⟩ := compareKeys_runs s key entry rfl rfl rfl rfl
  let m := put s 12 [p,q]
  have spl := splitOrderFlags_runs m p q [] rfl
  let staged := put (put s 12 [q]) 11 [p]
  have est : put (put m 12 [q]) 11 [p] = staged := by simp [m,staged]
  have m11 : m 11 = [] := rfl
  rw [m11,est] at spl
  have emitOld (buf : Store 12) :
      emitHead.Run buf (2*(buf 4).length+2)
        (put (put buf 4 []) 13 ((StackLookup.field (buf 4)).reverse++buf 13)) :=
    emitKeyAt_runs 4 13 2 (by decide) (by decide) (by decide) buf
  have emitNew (buf : Store 12) :
      emitQuery.Run buf (2*(buf 3).length+2)
        (put (put buf 3 []) 13 ((StackLookup.field (buf 3)).reverse++buf 13)) :=
    emitKeyAt_runs 3 13 2 (by decide) (by decide) (by decide) buf
  have wp : (staged 4) = b := rfl
  have wq : (staged 3) = a := rfl
  have cut : (staged 13) = acc := rfl
  have prev := min_le_right a.length b.length
  change t ≤ 4*min a.length b.length+6 at ht
  by_cases e : entry < key
  · have flag : headLess (tops staged) = true := by
      change (([p] : Word).head? == some true) = true
      simp [p,e]
    have yes := emitOld staged
    rw [wp,cut] at yes
    let out := insertStore outside (numericKeys rest) a [] ((StackLookup.field b).reverse++acc)
    have eq : put (put staged 4 []) 13 ((StackLookup.field b).reverse++acc) =
        put (put out 12 [q]) 11 [p] := by funext j; fin_cases j <;> rfl
    rw [eq] at yes
    have clean := clearFlags out p q
    have reset : put (put out 11 []) 12 [] = out := by funext j; fin_cases j <;> rfl
    rw [reset] at clean
    have cho := Block.test_yes (cond:=headLess)
      (no:=(Block.test queryLess emitQuery (clear 3)).seq emitHead) flag yes
    have run := Block.seq_run read (Block.seq_run comp (Block.seq_run spl (Block.seq_run cho clean)))
    simp only [if_pos e]
    refine ⟨5*b.length+3+(t+(2+((2*b.length+2+1)+8))),?_,?_⟩
    · dsimp [a,b] at *; omega
    · exact run
  · have flag : headLess (tops staged) = false := by
      change (([p] : Word).head? == some true) = false
      simp [p,e]
    let keep := if key < entry then (StackLookup.field a).reverse++acc else acc
    let ready := put (put staged 3 []) 13 keep
    have early : ∃ u ≤ 3*a.length+3, (Block.test queryLess emitQuery (clear 3)).Run staged u ready := by
      by_cases f : key < entry
      · have test : queryLess (tops staged) = true := by
          change (([q] : Word).head? == some true) = true
          simp [q,f]
        have r := emitNew staged
        rw [wq,cut] at r
        have z : put (put staged 3 []) 13 ((StackLookup.field a).reverse++acc) = ready := by simp [ready,keep,f]
        rw [z] at r
        exact ⟨2*a.length+3,by omega,Block.test_yes (cond:=queryLess) (no:=clear 3) test r⟩
      · have test : queryLess (tops staged) = false := by
          change (([q] : Word).head? == some true) = false
          simp [q,f]
        have r := clear_run 3 staged
        rw [wq] at r
        have e' : put staged 3 [] = ready := by
          have set : (put staged 3 []) 13 = acc := rfl
          simp only [ready,keep,if_neg f,← set,put_same]
        rw [e'] at r
        exact ⟨3*a.length+2,by omega,Block.test_no (cond:=queryLess) (yes:=emitQuery) test r⟩
    obtain ⟨u,hu,advance⟩ := early
    have last := emitOld ready
    have lv : ready 4 = b := rfl
    have la : ready 13 = keep := rfl
    rw [lv,la] at last
    let out := insertStore outside (numericKeys rest) [] [] ((StackLookup.field b).reverse++keep)
    have finish : put (put ready 4 []) 13 ((StackLookup.field b).reverse++keep) =
        put (put out 12 [q]) 11 [p] := by funext j; fin_cases j <;> rfl
    rw [finish] at last
    have clean := clearFlags out p q
    have reset : put (put out 11 []) 12 [] = out := by funext j; fin_cases j <;> rfl
    rw [reset] at clean
    have ch := Block.test_no (cond:=headLess) (yes:=emitHead) flag (Block.seq_run advance last)
    have run := Block.seq_run read (Block.seq_run comp (Block.seq_run spl (Block.seq_run ch clean)))
    simp only [if_neg e]
    refine ⟨5*b.length+3+(t+(2+((u+(2*b.length+2)+1)+8))),?_,?_⟩
    · dsimp [a,b] at *; omega
    · exact run

#print axioms insertStep_runs

end WidthPaper.ReductionComplete.Normalize

