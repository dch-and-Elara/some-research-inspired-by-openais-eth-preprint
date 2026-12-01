import StackArithmetic
import VerifierConnection
import Mathlib.Tactic.FinCases

namespace WidthPaper.FinalHard

open Blocks Block
set_option autoImplicit false

private abbrev W := 7
private abbrev I : Bank W := 0
private abbrev O : Bank W := 1
private abbrev R : Bank W := 2
private abbrev X : Bank W := 3
private abbrev N : Bank W := 4
private abbrev Y : Bank W := 5
private abbrev F : Bank W := 6
private abbrev A : Bank W := 7
private abbrev T : Bank W := 8

attribute [local simp] W I O R X N Y F A T

private def snap (input output reverse nx np ny fuel acc temp : Word) : Store W
  | ⟨0,_⟩ => input
  | ⟨1,_⟩ => output
  | ⟨2,_⟩ => reverse
  | ⟨3,_⟩ => nx
  | ⟨4,_⟩ => np
  | ⟨5,_⟩ => ny
  | ⟨6,_⟩ => fuel
  | ⟨7,_⟩ => acc
  | ⟨_,_⟩ => temp

local macro "store_eq" : tactic => `(tactic| (funext j; fin_cases j <;> rfl))

private def headDests (i : Bank W) : Option (Bool → Bool) :=
  if i = R then some id else if i=X ∨ i=N then some (fun _ => true) else none

private def tailDests (i : Bank W) : Option (Bool → Bool) :=
  if i = R then some id else if i=N then some (fun _ => true) else none

private def savePair : Block W :=
  seq (scan I (· == some true) headDests) (all I tailDests)

private theorem savePair_run (x w : Word) :
    savePair.Run (snap (pairWord x w) [] [] [] [] [] [] [] []) (3*(pairWord x w).length+2)
      (snap [] [] (pairWord x w).reverse (marks x.length) (marks (pairWord x w).length)
        [] [] [] []) := by
  let rest := false :: (x++w)
  let s := snap (pairWord x w) [] [] [] [] [] [] [] []
  let mid := snap rest [] (marks x.length) (marks x.length) (marks x.length) [] [] [] []
  have hform : pairWord x w = marks x.length ++ rest := by
    simp [pairWord,marks,rest,List.append_assoc]
  have h₁ := scan_run I (· == some true) headDests s (marks x.length) rest
    (by change pairWord x w = _; exact hform) (by simp [marks]) rfl
  have hm : scanned I headDests s (marks x.length) rest = mid := by
    funext j
    fin_cases j <;> simp [scanned,headDests,snap,s,mid,marks,Fin.ext_iff]
  rw [hm,marks_len] at h₁
  have h₂ := all_run I tailDests mid
  change (all I tailDests).Run mid (3*rest.length+1) (scanned I tailDests mid rest []) at h₂
  have hs : scanned I tailDests mid rest [] =
      snap [] [] (pairWord x w).reverse (marks x.length) (marks (pairWord x w).length) [] [] [] [] := by
    rw [hform]
    funext j
    have hcount : List.replicate rest.length true ++ marks x.length =
        marks (x.length+rest.length) := by
      change marks rest.length ++ marks x.length = _
      rw [marks_concat,Nat.add_comm]
    fin_cases j <;> simp [scanned,tailDests,snap,mid,List.reverse_append,Fin.ext_iff,hcount]
  rw [hs] at h₂
  have ht : (3*x.length+1)+(3*rest.length+1) = 3*(pairWord x w).length+2 := by
    rw [hform,List.length_append,marks_len]
    omega
  exact ht ▸ seq_run h₁ h₂

private def sizeWitness : Block W :=
  seq (copyAdd N Y T) (seq (copyAdd X F T) (seq (copyAdd X F T)
    (seq (pushMarks F 1) (subtract Y F))))

private def sizeCost (n m : Nat) : Nat :=
  (6*m+2)+((6*n+2)+((6*n+2)+(3+(3*(2*n+1)+1))))

private theorem sizeWitness_run (r : Word) (n m : Nat) :
    sizeWitness.Run (snap [] [] r (marks n) (marks m) [] [] [] []) (sizeCost n m)
      (snap [] [] r (marks n) (marks m) (marks (m-(2*n+1))) [] [] []) := by
  let s₀ := snap [] [] r (marks n) (marks m) [] [] [] []
  let s₁ := snap [] [] r (marks n) (marks m) (marks m) [] [] []
  let s₂ := snap [] [] r (marks n) (marks m) (marks m) (marks n) [] []
  let s₃ := snap [] [] r (marks n) (marks m) (marks m) (marks (n+n)) [] []
  let s₄ := snap [] [] r (marks n) (marks m) (marks m) (marks (2*n+1)) [] []
  have h₁ := copyAdd_run (a := N) (b := Y) (tmp := T) (by decide) (by decide) (by decide) s₀ m rfl rfl
  have he₁ : put s₀ Y (marks m ++ s₀ Y) = s₁ := by
    change put s₀ Y (marks m ++ []) = s₁
    rw [List.append_nil]
    dsimp only [s₀,s₁]
    store_eq
  rw [he₁] at h₁
  have h₂ := copyAdd_run (a := X) (b := F) (tmp := T) (by decide) (by decide) (by decide) s₁ n rfl rfl
  have he₂ : put s₁ F (marks n ++ s₁ F) = s₂ := by
    change put s₁ F (marks n ++ []) = s₂
    rw [List.append_nil]
    dsimp only [s₁,s₂]
    store_eq
  rw [he₂] at h₂
  have h₃ := copyAdd_run (a := X) (b := F) (tmp := T) (by decide) (by decide) (by decide) s₂ n rfl rfl
  have he₃ : put s₂ F (marks n ++ s₂ F) = s₃ := by
    change put s₂ F (marks n ++ marks n) = s₃
    rw [marks_concat]
    dsimp only [s₂,s₃]
    store_eq
  rw [he₃] at h₃
  have h₄ := pushMarks_run F 1 s₃
  have he₄ : put s₃ F (marks 1 ++ s₃ F) = s₄ := by
    change put s₃ F (marks 1 ++ marks (n+n)) = s₄
    rw [marks_concat,show 1+(n+n)=2*n+1 by omega]
    dsimp only [s₃,s₄]
    store_eq
  rw [he₄] at h₄
  have h₅ := subtract_run (a := Y) (b := F) (by decide) s₄ m (2*n+1) rfl rfl
  have he₅ : put (put s₄ Y (marks (m-(2*n+1)))) F [] =
      snap [] [] r (marks n) (marks m) (marks (m-(2*n+1))) [] [] [] := by
    dsimp only [s₄]
    store_eq
  rw [he₅] at h₅
  exact seq_run h₁ (seq_run h₂ (seq_run h₃ (seq_run h₄ h₅)))

private def checkWitness (C d : Nat) : Block W :=
  seq (polynomial X F A T C d) (subtract Y F)

private theorem checkWitness_run (r : Word) (n m w C d : Nat) :
    (checkWitness C d).Run (snap [] [] r (marks n) (marks m) (marks w) [] [] [])
      (polyCost n C d+(3*(C*(n+2)^d)+1))
      (snap [] [] r (marks (n+2)) (marks m) (marks (w-C*(n+2)^d)) [] [] []) := by
  let s := snap [] [] r (marks n) (marks m) (marks w) [] [] []
  let mid := snap [] [] r (marks (n+2)) (marks m) (marks w) (marks (C*(n+2)^d)) [] []
  have h₁ := polynomial_run (a := X) (b := F) (acc := A) (tmp := T)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s n C d rfl rfl rfl rfl
  have he : put (put s X (marks (n+2))) F (marks (C*(n+2)^d)) = mid := by
    dsimp only [s,mid]
    store_eq
  rw [he] at h₁
  have h₂ := subtract_run (a := Y) (b := F) (by decide) mid w (C*(n+2)^d) rfl rfl
  have he₂ : put (put mid Y (marks (w-C*(n+2)^d))) F [] =
      snap [] [] r (marks (n+2)) (marks m) (marks (w-C*(n+2)^d)) [] [] [] := by
    dsimp only [mid]
    store_eq
  rw [he₂] at h₂
  exact seq_run h₁ h₂

private def emitClock (S C d : Nat) : Block W :=
  seq (polynomial N F A T C d) (seq (pushMarks Y S) (seq (subtract F Y)
    (seq (move R O) (seq (changeOne O (.push false)) (countInto F [O])))))

private def emitCost (S C d m : Nat) : Nat :=
  polyCost m C d+((2*S+1)+((3*S+1)+((3*m+1)+(2+(3*(C*(m+2)^d-S)+1)))))

private theorem emitClock_run (pair : Word) (n S C d : Nat) :
    ∃ out, (emitClock S C d).Run
      (snap [] [] pair.reverse (marks n) (marks pair.length) [] [] [] [])
      (emitCost S C d pair.length) out ∧
      out O = fuelWord (C*(pair.length+2)^d-S) pair := by
  let m := pair.length
  let value := C*(m+2)^d
  let fuel := value-S
  let s₀ := snap [] [] pair.reverse (marks n) (marks m) [] [] [] []
  let s₁ := snap [] [] pair.reverse (marks n) (marks (m+2)) [] (marks value) [] []
  let s₂ := snap [] [] pair.reverse (marks n) (marks (m+2)) (marks S) (marks value) [] []
  let s₃ := snap [] [] pair.reverse (marks n) (marks (m+2)) [] (marks fuel) [] []
  let s₄ := snap [] pair [] (marks n) (marks (m+2)) [] (marks fuel) [] []
  let s₅ := snap [] (false::pair) [] (marks n) (marks (m+2)) [] (marks fuel) [] []
  have h₁ := polynomial_run (a := N) (b := F) (acc := A) (tmp := T)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s₀ m C d rfl rfl rfl rfl
  have e₁ : put (put s₀ N (marks (m+2))) F (marks value) = s₁ := by
    dsimp only [s₀,s₁]
    store_eq
  rw [e₁] at h₁
  have h₂ := pushMarks_run Y S s₁
  have e₂ : put s₁ Y (marks S ++ s₁ Y) = s₂ := by
    change put s₁ Y (marks S ++ []) = s₂
    rw [List.append_nil]
    dsimp only [s₁,s₂]
    store_eq
  rw [e₂] at h₂
  have h₃ := subtract_run (a := F) (b := Y) (by decide) s₂ value S rfl rfl
  have e₃ : put (put s₂ F (marks (value-S))) Y [] = s₃ := by
    dsimp only [s₂,s₃,fuel]
    store_eq
  rw [e₃] at h₃
  have h₄ := move_run R O (by decide) s₃
  have e₄ : put (put s₃ R []) O ((s₃ R).reverse ++ s₃ O) = s₄ := by
    change put (put s₃ R []) O (pair.reverse.reverse ++ []) = s₄
    rw [List.reverse_reverse,List.append_nil]
    dsimp only [s₃,s₄]
    store_eq
  rw [e₄,show (s₃ R).length = m by exact List.length_reverse] at h₄
  have h₅ := changeOne_run O (.push false) s₄
  have e₅ : put s₄ O ((StackOp.push false).apply (s₄ O)) = s₅ := by
    change put s₄ O (false::pair) = s₅
    dsimp only [s₄,s₅]
    store_eq
  rw [e₅] at h₅
  have h₆ := countInto_run F [O] s₅
  rw [show (s₅ F).length = fuel from marks_len _] at h₆
  refine ⟨_,seq_run h₁ (seq_run h₂ (seq_run h₃ (seq_run h₄ (seq_run h₅ h₆)))),?_⟩
  rw [counted_target _ _ _ _ (by decide) (by simp),show (s₅ F).length = fuel from marks_len _]
  rfl

private def rejectClock : Block W := changeOne O (.push false)

private def validClock (S C d : Nat) : Block W :=
  seq (changeOne I .pop) (seq savePair (seq sizeWitness (seq (checkWitness C d)
    (test (nonempty Y) rejectClock (emitClock S C d)))))

def prepareClock (p : Program) (C d : Nat) : Block W :=
  test (fun v => v I == some true) (validClock p.switches C d) rejectClock

def prepareCost (p : Program) (C d n m : Nat) : Nat :=
  2+(3*m+2)+sizeCost n m+(polyCost n C d+(3*(C*(n+2)^d)+1))+emitCost p.switches C d m+4

theorem prepareClock_reject (p : Program) (C d : Nat) :
    (Program.primitive (prepareClock p C d).machine).Runs [false] 3 [false] := by
  let s := snap [false] [] [] [] [] [] [] [] []
  have h := changeOne_run O (.push false) s
  have b := test_no (yes := validClock p.switches C d)
    (cond := fun v => v I == some true) (by rfl) h
  have e : (prepareClock p C d).machine.initial [false] =
      ⟨(prepareClock p C d).entry,s⟩ := by
    unfold Machine.initial
    congr 1
    funext j
    fin_cases j <;> rfl
  exact .primitive (e.symm ▸ b.physical)

theorem prepareClock_pair (p : Program) (C d : Nat) (x w : Word) :
    ∃ t ≤ prepareCost p C d x.length (pairWord x w).length,
      (Program.primitive (prepareClock p C d).machine).Runs (true :: pairWord x w) t
        (if w.length ≤ witnessCapacity C d x
          then fuelWord (requestedFuel p C d x w) (pairWord x w) else [false]) := by
  let s := snap (true :: pairWord x w) [] [] [] [] [] [] [] []
  let n := x.length
  let m := (pairWord x w).length
  let r := (pairWord x w).reverse
  let cap := C*(n+2)^d
  let ck := snap [] [] r (marks (n+2)) (marks m) (marks (w.length-cap)) [] [] []
  have h₁ := changeOne_run I .pop s
  have e₁ : put s I (StackOp.pop.apply (s I)) = snap (pairWord x w) [] [] [] [] [] [] [] [] := by
    change put s I (pairWord x w) = _
    dsimp only [s]
    store_eq
  rw [e₁] at h₁
  have h₂ := savePair_run x w
  have h₃ := sizeWitness_run r n m
  have ew : m-(2*n+1)=w.length := by
    simp [m,n,pairWord]
    omega
  rw [ew] at h₃
  have h₄ := checkWitness_run r n m w.length C d
  have h₅ : ∃ t ≤ emitCost p.switches C d m+3, ∃ post,
      (test (nonempty Y) rejectClock (emitClock p.switches C d)).Run ck t post ∧
      post O = (if w.length ≤ witnessCapacity C d x
        then fuelWord (requestedFuel p C d x w) (pairWord x w) else [false]) := by
    by_cases hw : w.length ≤ witnessCapacity C d x
    · have hcap : w.length-cap=0 := Nat.sub_eq_zero_of_le hw
      have e : ck = snap [] [] r (marks (n+2)) (marks m) [] [] [] [] := by simp [ck,hcap]
      obtain ⟨post,hr,ho⟩ := emitClock_run (pairWord x w) (n+2) p.switches C d
      have hb : nonempty Y (tops ck) = false := by rw [e]; rfl
      refine ⟨emitCost p.switches C d m+1,by omega,post,test_no hb (e.symm ▸ hr),?_⟩
      rw [if_pos hw]
      exact ho
    · have hn : 0 < w.length-cap := by
        change ¬ w.length ≤ cap at hw
        omega
      have hb : nonempty Y (tops ck) = true := by
        change (marks (w.length-cap)).head?.isSome = true
        obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w.length-cap≠0)
        rw [hu]
        rfl
      refine ⟨3,by omega,_,test_yes hb (changeOne_run O (.push false) ck),?_⟩
      rw [if_neg hw,put_here]
      rfl
  obtain ⟨t,ht,post,hr,ho⟩ := h₅
  have sub := seq_run h₁ (seq_run h₂ (seq_run h₃ (seq_run h₄ hr)))
  have run := test_yes (no := rejectClock) (cond := fun v => v I == some true) (by rfl) sub
  have e : (prepareClock p C d).machine.initial (true :: pairWord x w) =
      ⟨(prepareClock p C d).entry,s⟩ := by
    unfold Machine.initial
    congr 1
    funext j
    fin_cases j <;> rfl
  refine ⟨_,?_,.primitive (e.symm ▸ ho ▸ run.physical)⟩
  unfold prepareCost
  change 2 + ((3*m+2)+(sizeCost n m+((polyCost n C d+(3*cap+1))+t)))+1 ≤
      2+(3*m+2)+sizeCost n m+(polyCost n C d+(3*cap+1))+emitCost p.switches C d m+4
  omega

open Paper7.ReductionLanguages (PolyBound)

private theorem powerCost_mono (C d : Nat) {m n : Nat} (hm : m ≤ n) :
    powerCost m C d ≤ powerCost n C d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hpow := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hm d)
    have h₁ := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hm) 5
    have h₂ := Nat.mul_le_mul hpow h₁
    have h₃ := Nat.mul_le_mul_left 3 (Nat.mul_le_mul hpow hm)
    simp only [powerCost,mulCost]
    omega

private theorem powerCost_poly (C d : Nat) : PolyBound (fun n => powerCost n C d) := by
  induction d with
  | zero => exact PolyBound.constant 1
  | succ d ih =>
    have base : PolyBound (fun n : Nat => n) := PolyBound.identity
    have hp := (PolyBound.constant C).mul (base.pow d)
    have hleft := (hp.mul (((PolyBound.constant 6).mul base).add (PolyBound.constant 5))).add
      (PolyBound.constant 1)
    have hright := ((PolyBound.constant 3).mul (hp.mul base)).add (PolyBound.constant 1)
    exact ih.add (hleft.add hright)

private theorem polyCost_poly (C d : Nat) : PolyBound (fun n => polyCost n C d) := by
  have base : PolyBound (fun n : Nat => n) := PolyBound.identity
  exact (PolyBound.constant 5).add ((PolyBound.constant (2*C+1)).add
    ((powerCost_poly C d).comp (base.add (PolyBound.constant 2))))

def clockEnvelope (p : Program) (C d l : Nat) : Nat :=
  40*(l+1)+2*polyCost l C d+6*(C*(l+2)^d)+5*p.switches+30

theorem clockEnvelope_poly (p : Program) (C d : Nat) :
    PolyBound (fun l => clockEnvelope p C d l) := by
  have base : PolyBound (fun l : Nat => l) := PolyBound.identity
  have pow := (PolyBound.constant C).mul ((base.add (PolyBound.constant 2)).pow d)
  have linear := (PolyBound.constant 40).mul (base.add (PolyBound.constant 1))
  have h := (linear.add ((PolyBound.constant 2).mul (polyCost_poly C d))).add ((PolyBound.constant 6).mul pow)
  exact (h.add (PolyBound.constant (5*p.switches))).add (PolyBound.constant 30)

theorem prepareCost_le (p : Program) (C d n m l : Nat) (hn : n ≤ l) (hm : m ≤ l) :
    prepareCost p C d n m ≤ clockEnvelope p C d l := by
  have p₁ : polyCost n C d ≤ polyCost l C d := by
    unfold polyCost
    have h := powerCost_mono C d (Nat.add_le_add_right hn 2)
    omega
  have p₂ : polyCost m C d ≤ polyCost l C d := by
    unfold polyCost
    have h := powerCost_mono C d (Nat.add_le_add_right hm 2)
    omega
  have p₃ := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) d)
  have p₄ := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hm 2) d)
  unfold prepareCost clockEnvelope sizeCost emitCost
  omega

end WidthPaper.FinalHard

#print axioms WidthPaper.FinalHard.prepareClock_pair
#print axioms WidthPaper.FinalHard.prepareClock_reject
#print axioms WidthPaper.FinalHard.prepareCost_le
#print axioms WidthPaper.FinalHard.clockEnvelope_poly
