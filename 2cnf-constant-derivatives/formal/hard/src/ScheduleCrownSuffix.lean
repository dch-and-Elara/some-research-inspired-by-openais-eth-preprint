import ScheduleCrownPathAppend

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def appendCrownSuffix {d : Nat} (payload count inner outer guards edges : Bank d) : Block (d+14+18) :=
  let l := firstBanks d 12
  (liftBlock (firstBanks (d+14) 16) (appendPathEdges payload count edges)).seq
    (appendOuterEdges (l inner) (l outer) (l guards) (nextBanks d 12 8))

def crownSuffixBudget (M inBits : Nat) : Nat :=
  let path := (24*M+33)*M+18*M+6*inBits+13
  path+(((28*M+75)*M+12)*M+24*M+6*path+11)

/-- Append the second payload and the full outer crown on the same
physical run, using the inner rectangle edge stream as its prefix. -/
theorem appendCrownSuffix_runs {d : Nat} (s : Store d) (payload count inner outer guards edges : Bank d)
    (a p i o r M : Nat) (old : Word)
    (ha : s payload = marks a) (hp : s count = marks p) (hi : s inner = marks i) (ho : s outer = marks o)
    (hr : s guards = marks r) (he : s edges = old) (pathFit : a+p ≤ M) (crownFit : max (o+r) (i+r) ≤ M) :
    ∃ t ≤ crownSuffixBudget M old.length,
      (appendCrownSuffix payload count inner outer guards edges).Run
        (@twoStores (d+14) 16 (@twoStores d 12 s (fun _ => [])) (fun _ => [])) t
        (@twoStores (d+14) 16 (@twoStores d 12 s
          (payloadStore 0 (a+(p-1)) ((pathEdgeWire a p).reverse++old)))
          (outerCrownStore i o 0 r ((outerEdgeWire i o r).reverse++(pathEdgeWire a p).reverse++old))) := by
  let mid := (pathEdgeWire a p).reverse++old
  let q := payloadStore 0 (a+(p-1)) mid
  let l := firstBanks d 12
  let x := nextBanks d 12 8
  obtain ⟨u,hu,A⟩ := appendPathEdges_runs s payload count edges a p M old ha hp he pathFit
  have h₁ : (@twoStores d 12 s q) (l inner) = marks i := (twoStores_left _ _ _).trans hi
  have h₂ : (@twoStores d 12 s q) (l outer) = marks o := (twoStores_left _ _ _).trans ho
  have h₃ : (@twoStores d 12 s q) (l guards) = marks r := (twoStores_left _ _ _).trans hr
  have h₄ : (@twoStores d 12 s q) x = mid := (twoStores_right _ _ _).trans rfl
  obtain ⟨t,ht,B⟩ := appendOuterEdges_runs (@twoStores d 12 s q) (l inner) (l outer) (l guards) x
    i o r M mid h₁ h₂ h₃ h₄ crownFit
  have keep := grow_on_bank A x
  have before : (@twoStores d 12 s (fun _ => [])) x = [] := twoStores_right _ _ _
  rw [before,h₄,List.length_nil,Nat.zero_add] at keep
  have run := Block.seq_run (lift_first_run (fun _ : Bank 16 => []) A) B
  have shape : (outerEdgeWire i o r).reverse++mid =
      (outerEdgeWire i o r).reverse++(pathEdgeWire a p).reverse++old := (List.append_assoc ..).symm
  rw [shape] at run
  exact ⟨u+t,by simp only [crownSuffixBudget]; omega,run⟩

#print axioms appendCrownSuffix_runs

end WidthPaper.ReductionComplete.Normalize
