import LaneBank
import SlotMeaning
import ClauseEffect

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev loaded (base : Bank Word) (q : NumCursor) (cs : List NumClause) (acc : Word)
    (c : NumClause) := withLanes base q cs acc c.head? c[1]? true

def validTip : NumCursor → Prop
  | .tip _ v _ => v ≠ []
  | _ => True

private theorem side_raw (q : NumCursor) (ok : validTip q) :
    (if (tipWord q).head?.isSome && (sideWord q).head? != some true then 2 else 1 : Nat) =
      (sideSlot (bornSide q)).val := by
  cases q with
  | idle | anchor => rfl
  | tip a v b =>
    change v ≠ [] at ok
    cases v with
    | nil => contradiction
    | cons => cases b <;> rfl

theorem side_loaded (base : Bank Word) (q : NumCursor) (cs : List NumClause) (acc : Word)
    (l r : Option NumLiteral) (ok : validTip q) :
    freshSlot (tops (withLanes base q cs acc l r true)) = (sideSlot (bornSide q)).val :=
  side_raw q ok

def laneFresh (q : NumCursor) : Option NumLiteral → Bool
  | none => false
  | some l => noMatch q l.2

def laneHit (row : Nat) (q : NumCursor) : Option NumLiteral → Bool
  | none => false
  | some l => l.1 == row.testBit (physicalSlot q l.2)

private theorem register_fresh (base : Bank Word) (q : NumCursor) (cs : List NumClause)
    (acc : Word) (l r : Option NumLiteral) :
    let t := tops (withLanes base q cs acc l r true)
    freshLit leftSign leftAnchor leftTip t = laneFresh q l ∧
    freshLit rightSign rightAnchor rightTip t = laneFresh q r := by
  have test (k : NumLiteral) :
      ((some (k.2 == anchorWord q) : Option Bool) != some true &&
       (some (k.2 == tipWord q) : Option Bool) != some true) = noMatch q k.2 := by
    unfold noMatch
    cases (k.2 == anchorWord q) <;> cases (k.2 == tipWord q) <;> rfl
  constructor
  · cases l with | none => rfl | some k => exact test k
  · cases r with | none => rfl | some k => exact test k

private theorem register_hit (row : Nat) (base : Bank Word) (q : NumCursor) (cs : List NumClause)
    (acc : Word) (l r : Option NumLiteral) (ok : validTip q) :
    hit row (tops (withLanes base q cs acc l r true)) = (laneHit row q l || laneHit row q r) := by
  let t := tops (withLanes base q cs acc l r true)
  have slot : freshSlot t = (sideSlot (bornSide q)).val := side_raw q ok
  have oneLane (k : Option NumLiteral) :
      ((laneSign k).head? == some (row.testBit
        (if (laneEq k (anchorWord q)).head? == some true then 0 else
         if (laneEq k (tipWord q)).head? == some true then
           (if (sideWord q).head? == some true then 2 else 1) else freshSlot t))) =
      laneHit row q k := by
    cases k with
    | none => rfl
    | some k =>
      rw [slot]
      by_cases ha : k.2 = anchorWord q <;> by_cases hv : k.2 = tipWord q <;>
        simp [laneSign,laneEq,laneHit,physicalSlot,ha,hv]
  exact congrArg₂ Bool.or (oneLane l) (oneLane r)

theorem picked_semantic (base : Bank Word) (q : NumCursor) (cs : List NumClause) (acc : Word)
    (c : NumClause) (ar : c.length ≤ 2) (keys : ∀ l ∈ c, l.2 ≠ []) :
    picked (loaded base q cs acc c) = (findNew q c).getD [] := by
  obtain ⟨lf,rf⟩ := register_fresh base q cs acc c.head? c[1]?
  unfold picked
  rw [lf,rf]
  obtain _ | ⟨a,_ | ⟨b,_ | ⟨z,zs⟩⟩⟩ := c
  · rfl
  · have e := noMatch_eq q a.2 (keys a (by simp))
    change (if noMatch q a.2 then a.2 else []) = _
    cases h : (q.loc a.2).isNone <;> simp [findNew,e,h]
  · have e := noMatch_eq q a.2 (keys a (by simp))
    have f := noMatch_eq q b.2 (keys b (by simp))
    change (if noMatch q a.2 then a.2 else if noMatch q b.2 then b.2 else []) = _
    cases h : (q.loc a.2).isNone <;> cases k : (q.loc b.2).isNone <;> simp [findNew,e,f,h,k]
  · simp at ar

theorem table_semantic (base : Bank Word) (q : NumCursor) (cs : List NumClause) (acc : Word)
    (c : NumClause) (ar : c.length ≤ 2) (keys : ∀ l ∈ c, l.2 ≠ [])
    (meet : c = [] ∨ ∃ k ∈ c, (q.loc k.2).isSome = true) (ok : validTip q) :
    frameTable (loaded base q cs acc c) = clauseOnWords (clauseLoc q c) c := by
  funext row
  rw [frameTable,register_hit _ _ _ _ _ _ _ ok]
  have lit (k : NumLiteral) (hk : k ∈ c) : laneHit (StackKey.rowNumber row).val q (some k) =
      (digitLoc (clauseLoc q c) row k.2 == k.1) := by
    rw [laneHit,physicalSlot_eq _ _ (keys k hk),numbered_digit,digitLoc,literal_slot ar meet hk]
    change (k.1 == row _) = (row (sourceSlot q k.2) == k.1)
    cases k.1 <;> cases row (sourceSlot q k.2) <;> rfl
  obtain _ | ⟨a,_ | ⟨b,_ | ⟨z,zs⟩⟩⟩ := c
  · rfl
  · simpa [clauseOnWords,laneHit] using lit a (by simp)
  · simpa [clauseOnWords] using congrArg₂ Bool.or (lit a (by simp)) (lit b (by simp))
  · simp at ar

#print axioms picked_semantic
#print axioms table_semantic
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
