import TailBounds

namespace WidthPaper.FinalTail

open Emitter

theorem eraseDups_length_le {A : Type} [BEq A] (xs : List A) : xs.eraseDups.length ≤ xs.length := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ ((eraseDups_length_le (xs.filter fun b => !b == x)).trans (List.length_filter_le _ _))
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem pathBags_count (a n : Nat) : (pathBags a n).length = n := by
  have hl := ids_length a n
  unfold pathBags pathPairs
  cases h : ids a n with
  | nil => simp [h] at hl; simp [hl]
  | cons x xs =>
    simp only [h,List.length_cons] at hl
    simp [List.length_zip,hl.symm]

def helperCount (g : RawLayout) (inputs : Nat) : Nat :=
  (helperIds (g.n+padding g inputs) inputs).length

def guardCount (m : Nat) : Nat := 3*(1+2*Nat.clog 2 m)

theorem tail_bag_count (g : RawLayout) (inputs n : Nat) (z : Bool) :
    let m := helperCount g inputs
    (tailFields g inputs n z).bags.size = g.bags.size + padding g inputs +
      payloadSize z n + m + payloadSize z (2*m+n) := by
  simp [tailFields,broadcast,helperCount,pathBags_count,Nat.add_assoc]

theorem tail_dimensions (g : RawLayout) (inputs n : Nat) (z : Bool) :
    let m := helperCount g inputs
    let r := guardCount m
    (tailFields g inputs n z).n = g.n+padding g inputs+payloadSize z n+m+r+payloadSize z (2*m+n)+r ∧
    (tailFields g inputs n z).k = 2*m+n+2*r := by
  simp only [tailFields,helperCount,guardCount,List.length_cons,bitRects_length,List.length_range]
  omega

theorem tail_bag_sizes (g : RawLayout) (inputs n : Nat) (z : Bool) (B : Nat)
    (hB : 2 ≤ B) (h : ∀ b ∈ g.bags.toList, b.length ≤ B) :
    ∀ b ∈ (tailFields g inputs n z).bags.toList, b.length ≤ B+2*guardCount (helperCount g inputs) := by
  unfold tailFields helperCount
  dsimp only
  generalize padding g inputs = pad
  generalize helperIds (g.n+pad) inputs = hs
  generalize payloadSize z n = p
  generalize payloadSize z (2*hs.length+n) = p'
  let a := g.n+pad+p+hs.length
  let ms := ids (g.n+pad+p) hs.length
  let r := 3*((ms,publicIds inputs ++ ids (g.n+pad) p) ::
    bitRects ms hs (List.range (Nat.clog 2 hs.length))).length
  let t := a+r+p'
  intro b hb
  change b ∈ broadcast (ids a r ++ ids t r)
    (g.bags.toList ++ pathBags g.n pad ++ pathBags (g.n+pad) p ++ ms.map (fun v => [v]) ++
      pathBags (a+r) p') at hb
  obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
  have hlen : b'.length ≤ B := by
    simp only [List.mem_append] at hb'
    rcases hb' with ((((hx | hx) | hx) | hx) | hx)
    · exact h _ hx
    · exact (pathBag_members hx).1.trans hB
    · exact (pathBag_members hx).1.trans hB
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
      exact (by decide : 1 ≤ 2).trans hB
    · exact (pathBag_members hx).1.trans hB
  calc
    _ = ((b' ++ (ids a r ++ ids t r)).eraseDups).length := List.length_mergeSort ..
    _ ≤ (b' ++ (ids a r ++ ids t r)).length := eraseDups_length_le _
    _ ≤ B+2*guardCount hs.length := by
      simp only [List.length_append,ids_length]
      have hr : r = guardCount hs.length := by dsimp [r,guardCount]; simp; omega
      omega

theorem tail_decoded_width {g : RawLayout} {inputs n : Nat} {z : Bool} {x : PathInstance} {B : Nat}
    (hx : (tailFields g inputs n z).toInstance = some x) (hB : 2 ≤ B)
    (h : ∀ b ∈ g.bags.toList, b.length ≤ B) :
    x.width ≤ B+2*guardCount (helperCount g inputs)-1 := by
  apply FinalEmitter.width_of_bag_bound
  intro b hb
  obtain ⟨_,_,_,he⟩ := layout_fields_of_decode hx
  have hm : b.map Fin.val ∈ (tailFields g inputs n z).bags.toList := by
    rw [← he]
    exact List.mem_map.mpr ⟨b,hb,rfl⟩
  simpa only [List.length_map] using tail_bag_sizes g inputs n z B hB h _ hm

#print axioms tail_bag_count
#print axioms tail_dimensions
#print axioms tail_decoded_width

end WidthPaper.FinalTail
