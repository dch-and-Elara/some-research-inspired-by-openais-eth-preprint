import ReductionNumbering

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open CNFTrace CrownCompose FinalTail

/-- Index of each literal rectangle emitted by the nested numerical loop. -/
noncomputable def rectNumber (m : Nat) : Rect m ≃ Fin (1+2*Nat.clog 2 m) :=
  Equiv.ofBijective
    (fun q => ⟨rectangleKey q,by
      rcases q with _ | ⟨j,b⟩
      · simp [rectangleKey]
      · have := j.isLt
        cases b <;> simp [rectangleKey,bitRank]; omega⟩)
    (by
      constructor
      · rintro (a|⟨a,x⟩) (b|⟨b,y⟩) h
        all_goals have eq := congrArg Fin.val h
        · rfl
        · dsimp [rectangleKey] at eq
          cases y
          · simp only [bitRank,Bool.false_eq_true,if_false,Nat.add_zero] at eq; omega
          · simp [bitRank] at eq
        · dsimp [rectangleKey] at eq; cases x <;> simp [bitRank] at eq
        · have hval : a.val = b.val := by
            cases x <;> cases y <;> simp [rectangleKey,bitRank] at eq <;> omega
          have hbit : x = y := by
            cases x <;> cases y <;> simp_all [rectangleKey,bitRank]
          exact congrArg some (Prod.ext (Fin.ext hval) hbit)
      · intro z
        by_cases hz : z.val = 0
        · exact ⟨none,Fin.ext hz.symm⟩
        · let j : Fin (Nat.clog 2 m) := ⟨(z.val-1)/2,by have := z.isLt; omega⟩
          let b := (z.val-1)%2 == 1
          refine ⟨some (j,b),Fin.ext ?_⟩
          change 1+2*((z.val-1)/2)+bitRank b = z.val
          by_cases h : (z.val-1)%2 = 1 <;> simp [b,bitRank,h] <;> omega)

theorem rectNumber_key (m : Nat) (q : Rect m) :
    (rectNumber m q).val = rectangleKey q := rfl

noncomputable def slotNumber (m : Nat) : Slots m ≃ Fin (guardCount m) :=
  (Equiv.prodCongr (rectNumber m) (Equiv.refl (Fin 3))).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _)))

theorem slotNumber_key (m : Nat) (p : Slots m) :
    (slotNumber m p).val = slotKey p := by
  change p.2.val+3*rectangleKey p.1 = _
  simp [slotKey,Nat.add_comm]

theorem slotNumber_three (m : Nat) (q : Rect m) (j : Fin 3) :
    (slotNumber m (q,j)).val = 3*(rectNumber m q).val+j.val := by
  rw [slotNumber_key,rectNumber_key]
  rfl

def actualRects (marks hs publics : List Nat) :
    List (List Nat × List Nat) :=
  (marks,publics) :: bitRects marks hs (List.range (Nat.clog 2 hs.length))

@[simp] theorem actualRects_length (marks hs publics : List Nat) :
    (actualRects marks hs publics).length = 1+2*Nat.clog 2 hs.length := by
  simp [actualRects,Nat.add_comm]

private theorem bitRects_at (marks hs ticks : List Nat) (i : Fin ticks.length) (b : Bool) :
    (bitRects marks hs ticks)[2*i.val+bitRank b]'(by
      rw [bitRects_length]
      have := i.isLt
      cases b <;> simp [bitRank]; omega) =
      bitRect marks hs (ticks.get i) b := by
  induction ticks with
  | nil => exact Fin.elim0 i
  | cons j js ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · cases b <;> rfl
    · have h : 2*k.succ.val+bitRank b = 2+(2*k.val+bitRank b) := by simp; omega
      simp only [bitRects,List.flatMap_cons] at ⊢
      rw [List.getElem_append_right (by simp; have := k.isLt; omega)]
      have h' : 2*k.succ.val+bitRank b-2 = 2*k.val+bitRank b := by omega
      simpa only [bitRects,List.length_cons,List.length_nil,h',List.get_cons_succ] using ih k

theorem actualRects_at (marks hs publics : List Nat) (q : Rect hs.length) :
    (actualRects marks hs publics)[(rectNumber hs.length q).val]'(by
      rw [actualRects_length]
      exact (rectNumber hs.length q).isLt) =
      match q with
      | none => (marks,publics)
      | some (i,b) => bitRect marks hs i.val b := by
  cases q with
  | none => rfl
  | some r =>
    obtain ⟨i,b⟩ := r
    have hidx : (rectNumber hs.length (some (i,b))).val = (2*i.val+bitRank b)+1 := by
      rw [rectNumber_key]
      simp only [rectangleKey]
      omega
    have hh := bitRects_at marks hs (List.range (Nat.clog 2 hs.length))
      ⟨i.val,by simp⟩ b
    simpa only [hidx,actualRects,List.getElem_cons_succ,List.get_eq_getElem,List.getElem_range] using hh

#print axioms rectNumber_key
#print axioms slotNumber_three
#print axioms actualRects_at

end WidthPaper.ReductionComplete






