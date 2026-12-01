import ReadTwoEndpoint
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace WidthPaper.ReadTwo.StackKey

private theorem boolNat_bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
private theorem boolNat_inj : Function.Injective Bool.toNat := by decide

def rowNumber (r : Row) : Fin 8 :=
  ⟨(r 0).toNat + 2*(r 1).toNat + 4*(r 2).toNat, by
    have h0 := boolNat_bound (r 0)
    have h1 := boolNat_bound (r 1)
    have h2 := boolNat_bound (r 2)
    omega⟩

theorem rowNumber_injective : Function.Injective rowNumber := by
  intro a b e
  have h := congrArg Fin.val e
  change (a 0).toNat + 2*(a 1).toNat + 4*(a 2).toNat =
    (b 0).toNat + 2*(b 1).toNat + 4*(b 2).toNat at h
  have ha0 := boolNat_bound (a 0)
  have ha1 := boolNat_bound (a 1)
  have ha2 := boolNat_bound (a 2)
  have hb0 := boolNat_bound (b 0)
  have hb1 := boolNat_bound (b 1)
  have hb2 := boolNat_bound (b 2)
  funext i
  fin_cases i
  · exact boolNat_inj (show (a 0).toNat = (b 0).toNat by omega)
  · exact boolNat_inj (show (a 1).toNat = (b 1).toNat by omega)
  · exact boolNat_inj (show (a 2).toNat = (b 2).toNat by omega)

theorem rowNumber_surjective : Function.Surjective rowNumber :=
  ((Fintype.bijective_iff_injective_and_card rowNumber).mpr
    ⟨rowNumber_injective,by simp [Row]⟩).2

def tableAt (j : Fin 256) : Table := fun r => j.val.testBit (rowNumber r).val

theorem tableAt_injective : Function.Injective tableAt := by
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · obtain ⟨r,hr⟩ := rowNumber_surjective ⟨i,hi⟩
    have he := congrFun h r
    simpa only [tableAt,hr] using he
  · have hp : (256 : Nat) ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 8 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le hp),Nat.testBit_lt_two_pow (b.isLt.trans_le hp)]

theorem tableAt_surjective : Function.Surjective tableAt :=
  ((Fintype.bijective_iff_injective_and_card tableAt).mpr
    ⟨tableAt_injective,by simp [Table,Row]⟩).2

/-- Bit position zero is the nonempty certificate bit. Each of the other
256 positions represents one of the tables on the eight slot assignments. -/
def word (k : Key) : Word :=
  k.2 :: List.ofFn (fun j : Fin 256 => decide (tableAt j ∈ k.1))

@[simp] theorem word_length (k : Key) : (word k).length = 257 := by simp only [word,List.length_cons,List.length_ofFn]

theorem word_injective : Function.Injective word := by
  intro a b e
  change a.2 :: _ = b.2 :: _ at e
  have ⟨hf,ht⟩ := List.cons.inj e
  apply Prod.ext _ hf
  ext t
  obtain ⟨j,rfl⟩ := tableAt_surjective t
  exact ⟨fun ha => of_decide_eq_true ((congrFun (List.ofFn_injective ht) j).symm.trans
      (decide_eq_true ha)),fun hb => of_decide_eq_true ((congrFun (List.ofFn_injective ht) j).trans
      (decide_eq_true hb))⟩

/-- The key row list may contain repeated entries, but each key has a
single price in every compressed executable frontier. -/
def UniquePrices (xs : Frontier) : Prop :=
  ∀ {key : Key} {a b : Nat}, (key,a) ∈ xs → (key,b) ∈ xs → a = b

theorem compact_unique (xs : Frontier) : UniquePrices (executableCompress xs) := by
  intro k a b ha hb
  exact Option.some.inj ((executable_mem_compress.mp ha).symm.trans
    (executable_mem_compress.mp hb))

theorem run_unique (es : List Event) (xs : Frontier) (h : UniquePrices xs) :
    UniquePrices (executableRun es xs) := by
  induction es generalizing xs with
  | nil => exact h
  | cons e es ih => exact ih _ (compact_unique _)

theorem initial_unique : UniquePrices executableInitial := by
  intro key a b ha hb
  simp only [executableInitial,List.mem_singleton,Prod.mk.injEq] at ha hb
  exact ha.2.trans hb.2.symm

theorem run_price_le (es : List Event) (xs : Frontier) (bound : Nat)
    (h : ∀ p ∈ xs, p.2 ≤ bound) :
    ∀ p ∈ executableRun es xs, p.2 ≤ bound+es.length := by
  induction es generalizing xs bound with
  | nil => simpa [executableRun] using h
  | cons e es ih =>
    have cap (p : Key × Nat) (hp : p ∈ executableCompress (executableExpand e xs)) : p.2 ≤ bound+1 := by
      obtain ⟨k,d⟩ := p
      have hm := mem_costs.mp (List.min?_mem (executable_mem_compress.mp hp))
      rw [executableExpand_eq] at hm
      obtain ⟨⟨source,cost⟩,hsrc,hmap⟩ := List.mem_flatMap.mp hm
      obtain ⟨⟨dest,δ⟩,hδ,he⟩ := List.mem_map.mp hmap
      have hd : δ ≤ 1 := by
        cases e <;> simp only [transitions,List.mem_cons,List.not_mem_nil,or_false,
          Prod.mk.injEq] at hδ <;> grind
      have eq := congrArg Prod.snd he
      change cost + δ = d at eq
      have hc := h (source,cost) hsrc
      change cost ≤ bound at hc
      change d ≤ bound + 1
      omega
    intro p hp
    have hx := ih _ _ cap p hp
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hx

theorem initial_prices (es : List Event)
    (p : Key × Nat) (hp : p ∈ executableRun es executableInitial) : p.2 ≤ es.length := by
  have h (x : Key × Nat) (hx : x ∈ executableInitial) : x.2 ≤ 0 := by
    simp only [executableInitial,List.mem_singleton] at hx
    simp [hx]
  simpa using run_price_le es executableInitial 0 h p hp

#print axioms word_injective
#print axioms run_unique
#print axioms initial_prices

end WidthPaper.ReadTwo.StackKey

