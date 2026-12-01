import ScheduleEventBroadcast

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

open private WidthPaper.ReductionComplete.Normalize.wireBagControl from ScheduleWireBagLoop

abbrev tableControl := firstBanks 12 100
abbrev tableWork := nextBanks 12 100

def triangleTableStore (F : Emitter.RawCNF) (w left t : Nat) (lhs rhs : List Nat) (out : Word) : Store 12 :=
  fun j => if j = 0 then marks left else if j = 1 then (numericCNFWire F).reverse
    else if j = 2 then marks F.length else if j = 3 then marks w else if j = 4 then marks t
    else if j = 5 then marks lhs.length else if j = 6 then (vertexRecords lhs).reverse
    else if j = 7 then (vertexRecords rhs).reverse else if j = 8 then out else []

def triangleTableEventStore (F : Emitter.RawCNF) (w t : Nat) (lhs rhs : List Nat) : Store 100 :=
  twoStores (twoStores (WidthPaper.ReductionComplete.Normalize.wireBagControl F w 0 t 0 [])
    (fun _ : Bank 58 => []) |> fun s => twoStores s (fun _ : Bank 12 => []))
    (broadcastBagStore [] (vertexRecords lhs).reverse (vertexRecords rhs).reverse 0 lhs.length [])

private def tablePulls : List (BankPull 12 100 (eventBroadcast 9)) :=
  [⟨3,realizedEvent (eventScan (eventControl 0)),by decide⟩,
   ⟨4,realizedEvent (eventScan (eventControl 4)),by decide⟩,
   ⟨2,realizedEvent (eventScan (eventControl 5)),by decide⟩,
   ⟨1,realizedEvent (eventScan (eventControl 6)),by decide⟩,
   ⟨5,eventBroadcast 4,by decide⟩,⟨6,eventBroadcast 7,by decide⟩,⟨7,eventBroadcast 10,by decide⟩]

def loadTriangleTableEvent : Block 114 := pullPlan (eventBroadcast 9) tablePulls

private theorem blankPair (a b : Nat) :
    (@twoStores a b (fun _ => []) (fun _ => [])) = fun _ => [] := by
  funext j
  unfold twoStores
  split <;> rfl

def triangleTableLoadTime (F : Emitter.RawCNF) (w t : Nat) (lhs rhs : List Nat) : Nat :=
  6*(w+t+F.length+(numericCNFWire F).length+lhs.length+(vertexRecords lhs).length+(vertexRecords rhs).length)+15

theorem loadTriangleTableEvent_runs (F : Emitter.RawCNF) (w left t : Nat)
    (lhs rhs : List Nat) (out : Word) :
    let s := triangleTableStore F w left t lhs rhs out
    loadTriangleTableEvent.Run (twoStores s (fun _ : Bank 100 => []))
      (triangleTableLoadTime F w t lhs rhs) (twoStores s (triangleTableEventStore F w t lhs rhs)) := by
  dsimp only
  let s := triangleTableStore F w left t lhs rhs out
  let z : Store 100 := fun _ => []
  have A := pullPlan_runs (eventBroadcast 9) tablePulls s z rfl
  have h₁ : s 1 = (numericCNFWire F).reverse := rfl
  have h₂ : s 2 = marks F.length := rfl
  have h₃ : s 3 = marks w := rfl
  have h₄ : s 4 = marks t := rfl
  have h₅ : s 5 = marks lhs.length := rfl
  have h₆ : s 6 = (vertexRecords lhs).reverse := rfl
  have h₇ : s 7 = (vertexRecords rhs).reverse := rfl
  have c : pullPlanTime tablePulls s = triangleTableLoadTime F w t lhs rhs := by
    simp only [pullPlanTime,tablePulls,triangleTableLoadTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      h₁,h₂,h₃,h₄,h₅,h₆,h₇,marks_len,List.length_reverse]
    omega
  have z' : z = @twoStores 86 12 (@twoStores 72 12 (@twoStores 12 58 (fun _ => []) (fun _ => []))
      (fun _ => [])) (fun _ => []) := by
    rw [blankPair,blankPair,blankPair]
  have fmt : pulledStore tablePulls s z = triangleTableEventStore F w t lhs rhs := by
    simp only [pulledStore,tablePulls,List.foldl_cons,List.foldl_nil,h₁,h₂,h₃,h₄,h₅,h₆,h₇,z',
      realizedEvent,eventScan,eventControl,eventBroadcast,twoStores_put_first,twoStores_put_next,
      twoStores_left,twoStores_right]
    unfold triangleTableEventStore
    congr 1
    · congr 1
      congr 1
      funext j
      fin_cases j <;> first | rfl | (simp [put]; rfl)
    · funext j
      fin_cases j <;> first | rfl | (simp [put]; rfl)
  rwa [fmt,c] at A

#print axioms loadTriangleTableEvent_runs

end WidthPaper.ReductionComplete.Normalize

