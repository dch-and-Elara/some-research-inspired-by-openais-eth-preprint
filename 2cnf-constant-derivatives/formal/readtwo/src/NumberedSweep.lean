import Unused

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false
set_option maxHeartbeats 3500000

open StackRawKeys (key)

inductive NumCursor
  | idle
  | anchor (a : Word)
  | tip (a v : Word) (side : Bool)

def NumCursor.loc : NumCursor → Word → Option (Fin 3)
  | .idle, _ => none
  | .anchor a, u => if u = a then some 0 else none
  | .tip a v side, u => if u = a then some 0 else if u = v then some (sideSlot side) else none

def numberedCursor {n : Nat} : Cursor n → NumCursor
  | .idle => .idle
  | .anchor a => .anchor (key a)
  | .tip a v side => .tip (key a) (key v) side

theorem numbered_loc {n : Nat} (q : Cursor n) (i : Fin n) :
    (numberedCursor q).loc (key i) = q.loc i := by
  cases q with
  | idle => rfl
  | anchor a =>
    have e : key i = key a ↔ i = a := (StackRawKeys.key_injective n).eq_iff
    simp [numberedCursor,NumCursor.loc,Cursor.loc,e]
  | tip a v side =>
    have e₁ : key i = key a ↔ i = a := (StackRawKeys.key_injective n).eq_iff
    have e₂ : key i = key v ↔ i = v := (StackRawKeys.key_injective n).eq_iff
    simp [numberedCursor,NumCursor.loc,Cursor.loc,e₁,e₂]

def containsId (v : Word) (c : NumClause) : Bool :=
  c.any fun l => l.2 == v

private theorem containsId_map {n : Nat} (v : Fin n) (c : Clause n) :
    containsId (key v) (c.map recordOf) = containsVar v c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have e : (key l.index == key v) = (l.index == v) := by
      by_cases h : l.index = v
      · simp [h]
      · have h' : key l.index ≠ key v := fun h' => h ((StackRawKeys.key_injective n) h')
        rw [beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr h']
    simp only [containsId,List.map_cons,List.any_cons,recordOf] at ih ⊢
    rw [e,ih]
    rfl

theorem pluck_map {A B : Type} (f : A → B) (p : B → Bool) (cs : List A) :
    pluck p (cs.map f) = (pluck (p ∘ f) cs).map (fun (a,rest) => (f a,rest.map f)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : p (f c) = true
    · simp [pluck,hc]
    · simp only [List.map_cons,pluck,Function.comp_apply,if_neg hc,ih]
      cases pluck (p ∘ f) cs <;> rfl

theorem pluck_numbered {n : Nat} (v : Fin n) (cs : List (Clause n)) :
    pluck (containsId (key v)) (cs.map (List.map recordOf)) =
      (pluck (containsVar v) cs).map (fun (a,rest) => (a.map recordOf,rest.map (List.map recordOf))) := by
  rw [pluck_map]
  congr 2
  funext c
  exact containsId_map v c

def findNew (q : NumCursor) (c : NumClause) : Option Word :=
  (c.find? fun l => (q.loc l.2).isNone).map Prod.snd

theorem findNew_numbered {n : Nat} (q : Cursor n) (c : Clause n) :
    findNew (numberedCursor q) (c.map recordOf) = (newVariable q c).map key := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    have e := numbered_loc q l.index
    by_cases h : (q.loc l.index).isNone = true
    · simp only [findNew,newVariable,List.map_cons,List.find?_cons,recordOf,e,h,Option.map_some]
    · simpa only [findNew,newVariable,List.map_cons,List.find?_cons,recordOf,e,h,if_false] using ih

#print axioms numbered_loc
#print axioms pluck_numbered
#print axioms findNew_numbered

end WidthPaper.ReadTwo.Complete
