import GateWalkStream
namespace WidthPaper.FinalHard.RawTableau.Unified
open WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.StackWire
set_option autoImplicit false

/-- Fourteen persistent stack banks; additional finite scratch banks start and
end empty. Fixed precomputed control embeds any smaller physical transition
table, with no runtime counter parsing or new oracle. -/
def pad {k : Nat} (s : Store 12) : Store k :=
  fun j => if h:j.val<14 then s ⟨j.val,h⟩ else []

theorem pad_base (s : Store 12) : pad s = s := by
  funext i;rw [pad,dif_pos i.isLt]

theorem add_blank {k e : Nat} (h : 12≤k) (s : Store 12) :
    twoStores (pad s : Store k) (fun _ : Bank e => [])=(pad s : Store (k+e+2)) := by
  funext i
  by_cases hi : i.val<k+2
  · unfold twoStores;rw [dif_pos hi];rfl
  · have hx : ¬i.val<14 := by omega
    unfold twoStores pad;rw [dif_neg hi,dif_neg hx]

theorem base_blank (s : Store 12) (e : Nat) :
    twoStores s (fun _ : Bank e => [])=(pad s : Store (12+e+2)) := by
  nth_rw 1 [←pad_base s];exact add_blank (le_refl 12) s

theorem pack_pad (s : Store 12) : GateWalk.pack s=pad s := by
  unfold GateWalk.pack Resident.blank PhysicalFields.blank
  rw [base_blank]
  exact add_blank (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)) s

def includeBanks {a b : Nat} (h : a≤b) : Bank a ↪ Bank b :=
  ⟨fun i=>⟨i.val,by have:=i.isLt;omega⟩,by intro i j he;exact Fin.ext (congrArg (fun j : Bank b=>j.val) he)⟩

theorem lift_pad {a b : Nat} (real : 12≤a) (h : a≤b) (s : Store 12) :
    liftStore (includeBanks h) (fun _=>[]) (pad s : Store a)=(pad s : Store b) := by
  funext i
  by_cases hi : i.val<a+2
  · let j : Bank a := ⟨i.val,hi⟩
    have eq : includeBanks h j=i := rfl
    have at_ := liftStore_at (includeBanks h) (fun _=>[]) (pad s : Store a) j
    rw [eq] at at_; exact at_
  · have none_ : location (includeBanks h) i=none := by
      cases hh : location (includeBanks h) i with
      | none => rfl
      | some j =>
        have e := congrArg Fin.val (location_some (includeBanks h) hh)
        change j.val=i.val at e
        have := j.isLt; omega
    have hx : ¬i.val<14 := by omega
    rw [liftStore,none_,pad,dif_neg hx];rfl

def place {a b : Nat} (h : a≤b) (p : Block a) : Block b := liftBlock (includeBanks h) p

theorem placed {a b : Nat} (real : 12≤a) (h : a≤b) {s z : Store 12} {p : Block a} {t : Nat}
    (run : p.Run (pad s) t (pad z)) :
    (place h p).Run (pad s) t (pad z) := by
  have H := liftRun (includeBanks h) (fun _=>[]) run
  rw [lift_pad real h,lift_pad real h] at H;exact H

end WidthPaper.FinalHard.RawTableau.Unified
#print axioms WidthPaper.FinalHard.RawTableau.Unified.placed
