import RawInvariantSound
import ReadTwoStackLookup

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false

open StackCanonical

/-- Integer IDs stay in binary. Comparison and occurrence bounds use
canonical digit equality, so no step iterates up to the declared domain. -/
def keysOf (cs : List NumClause) : List Word := cs.flatMap (List.map Prod.snd)

theorem keysOf_records {n : Nat} (cs : List (Clause n)) :
    keysOf (cs.map (List.map recordOf)) = StackRawKeys.keys cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [keysOf,List.map_cons,List.flatMap_cons,List.map_map,Function.comp_def,recordOf,
      StackRawKeys.keys,incidences,List.map_append] at *
    rw [ih]

def numReadTwo (cs : List NumClause) : Bool :=
  let keys := keysOf cs
  keys.all fun v => decide (keys.count v ≤ 2)

theorem numReadTwo_spec (x : Raw2CNF) :
    numReadTwo (x.clauses.map (List.map recordOf)) = true ↔ x.ReadTwo := by
  rw [StackRawKeys.readTwo_iff]
  simp only [numReadTwo,keysOf_records,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h k
    by_cases hk : k ∈ StackRawKeys.keys x.clauses
    · exact h k hk
    · simp [List.count_eq_zero_of_not_mem hk]
  · exact fun h k _ => h k

theorem budget_and_unused (x : Raw2CNF) :
    let ns := keysOf (x.clauses.map (List.map recordOf))
    (ns.dedup.length < x.n ∧ 0 < x.budget) ↔
      (x.used.card < x.n ∧ 0 < x.budget) := by
  intro ns
  have hm : ns = (incidences x.clauses).map StackRawKeys.key := keysOf_records _
  have hset : (ns.toFinset).card = x.used.card := by
    have hi : ns.toFinset = x.used.image StackRawKeys.key := by
      rw [hm]
      ext w
      simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,Raw2CNF.used,incidences]
    rw [hi,Finset.card_image_of_injective _ (StackRawKeys.key_injective _)]
  rw [← hset]
  have hd : ns.dedup.length = ns.toFinset.card := (List.card_toFinset ns).symm
  rw [hd]

#print axioms numReadTwo_spec
#print axioms budget_and_unused

end WidthPaper.ReadTwo.Complete
