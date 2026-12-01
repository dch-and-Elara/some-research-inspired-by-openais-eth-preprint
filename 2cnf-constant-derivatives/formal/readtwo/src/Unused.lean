import FinalInterface

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The scheduler can compute this number by charging only a last
occurrence of each variable. It equals the number of distinct IDs. -/
def lastCount : List Word → Nat
  | [] => 0
  | w::ws => (if w ∈ ws then 0 else 1)+lastCount ws

theorem lastCount_eq (ws : List Word) : lastCount ws = ws.toFinset.card := by
  induction ws with
  | nil => simp [lastCount]
  | cons w ws ih =>
    rw [List.toFinset_cons]
    by_cases h : w ∈ ws
    · simp [lastCount,h,ih,Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)]
    · have hn : w ∉ ws.toFinset := fun e => h (List.mem_toFinset.mp e)
      simp [lastCount,h,ih,Finset.card_insert_of_notMem hn,Nat.add_comm]

theorem lastCount_used (x : Raw2CNF) :
    lastCount (keysOf (x.clauses.map (List.map recordOf))) = x.used.card := by
  rw [lastCount_eq,keysOf_records]
  let k := @StackRawKeys.key x.n
  have eq : (StackRawKeys.keys x.clauses).toFinset = x.used.image k := by
    ext w
    simp only [List.mem_toFinset,StackRawKeys.keys,List.mem_map,Finset.mem_image,k,Raw2CNF.used,incidences]
  rw [eq,Finset.card_image_of_injective _ (StackRawKeys.key_injective _)]

/-- With validated indices, every distinct ID used consumes one available
coordinate. The binary count need never be converted to a unary count
larger than the input. -/
theorem unused_of_complement (x : Raw2CNF) :
    (∃ i : Fin x.n, x.Unused i) ↔
      lastCount (keysOf (x.clauses.map (List.map recordOf))) < x.n := by
  rw [lastCount_used]
  exact x.has_unused_iff

#print axioms lastCount_eq
#print axioms unused_of_complement

end WidthPaper.ReadTwo.Complete
