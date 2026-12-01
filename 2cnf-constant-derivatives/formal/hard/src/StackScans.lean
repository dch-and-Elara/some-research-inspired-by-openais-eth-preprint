import StackBlocks

namespace WidthPaper.FinalHard.Blocks

open Block
set_option autoImplicit false
variable {k : Nat}

def put (s : Store k) (i : Bank k) (w : Word) : Store k := fun j => if j=i then w else s j

@[simp] theorem put_here (s : Store k) (i : Bank k) (w : Word) : put s i w i = w := by simp [put]
theorem put_other (s : Store k) {i j : Bank k} (h : j ≠ i) (w : Word) :
    put s i w j = s j := by simp [put,h]

@[simp] theorem put_again (s : Store k) (i : Bank k) (u v : Word) :
    put (put s i u) i v = put s i v := by
  funext j
  by_cases h : j=i <;> simp [put,h]

@[simp] theorem put_same (s : Store k) (i : Bank k) : put s i (s i) = s := by
  funext j
  by_cases h : j=i <;> simp [put,h]

def changeOne (i : Bank k) (op : StackOp) : Block k :=
  atom fun _ j => if j=i then op else .keep

theorem changeOne_run (i : Bank k) (op : StackOp) (s : Store k) :
    (changeOne i op).Run s 2 (put s i (op.apply (s i))) := by
  have h := atom_run (fun _ j => if j=i then op else .keep) s
  have e : update (fun j => if j=i then op else .keep) s = put s i (op.apply (s i)) := by
    funext j
    by_cases h : j=i
    · subst j
      simp [update]
    · simp [update,h,put,StackOp.apply]
  exact e ▸ h

def nonempty (i : Bank k) (v : Tops k) : Bool := (v i).isSome

def scanOp (a : Bank k) (dest : Bank k → Option (Bool → Bool)) (v : Tops k) : Ops k :=
  fun j => if j=a then .pop else
    (((dest j).bind (fun f => (v a).map f)).map StackOp.push).getD .keep

def scan (a : Bank k) (cond : Option Bool → Bool) (dest : Bank k → Option (Bool → Bool)) : Block k :=
  loop (fun s => cond (s a)) (atom (scanOp a dest))

def scanned (a : Bank k) (dest : Bank k → Option (Bool → Bool))
    (s : Store k) (consumed rest : Word) : Store k :=
  fun j => if j=a then rest else
    match dest j with
    | none => s j
    | some f => (consumed.map f).reverse ++ s j

@[simp] theorem scanned_source (a : Bank k) (f : Bank k → Option (Bool → Bool))
    (s : Store k) (x y : Word) : scanned a f s x y a = y := by simp [scanned]

theorem scanned_other (a j : Bank k) (h : j ≠ a) (f : Bank k → Option (Bool → Bool))
    (s : Store k) (x y : Word) : scanned a f s x y j =
      match f j with | none => s j | some g => (x.map g).reverse ++ s j := by
  simp [scanned,h]

theorem scan_run (a : Bank k) (cond : Option Bool → Bool) (dest : Bank k → Option (Bool → Bool))
    (s : Store k) (xs tail : Word) (hs : s a = xs++tail)
    (hm : ∀ b ∈ xs, cond (some b) = true) (ht : cond tail.head? = false) :
    (scan a cond dest).Run s (3*xs.length+1) (scanned a dest s xs tail) := by
  induction xs generalizing s with
  | nil =>
    have e : scanned a dest s [] tail = s := by
      funext j
      by_cases h : j=a
      · subst j
        simpa using hs.symm
      · rw [scanned_other _ _ h]
        cases dest j <;> rfl
    rw [e]
    exact loop_done (by simpa [tops,hs] using ht)
  | cons b xs ih =>
    let mid := update (scanOp a dest (tops s)) s
    have hh : (tops s) a = some b := by simp [tops,hs]
    have ha : mid a = xs++tail := by simp [mid,update,scanOp,StackOp.apply,hs]
    have e : scanned a dest mid xs tail = scanned a dest s (b::xs) tail := by
      funext j
      by_cases h : j=a
      · subst j
        simp
      · rw [scanned_other _ _ h,scanned_other _ _ h]
        cases hf : dest j with
        | none => simp [mid,update,scanOp,h,hf,StackOp.apply]
        | some f => simp [mid,update,scanOp,h,hf,hh,StackOp.apply,List.reverse_cons,List.append_assoc]
    have later := ih mid ha (fun z hz => hm z (by simp [hz]))
    rw [e] at later
    have run := loop_step (cond := fun v => cond (v a)) (by
      change cond (tops s a) = true
      rw [hh]
      exact hm b (by simp))
      (atom_run (scanOp a dest) s) later
    have htime : 2+(3*xs.length+1)+1 = 3*(b::xs).length+1 := by simp; omega
    exact htime ▸ run

def all (a : Bank k) (dest : Bank k → Option (Bool → Bool)) : Block k :=
  scan a Option.isSome dest

theorem all_run (a : Bank k) (dest : Bank k → Option (Bool → Bool)) (s : Store k) :
    (all a dest).Run s (3*(s a).length+1) (scanned a dest s (s a) []) :=
  scan_run a _ dest s (s a) [] (by simp) (by simp) rfl

def marks (n : Nat) : Word := List.replicate n true

theorem marks_concat (m n : Nat) : marks m ++ marks n = marks (m+n) := by
  induction m with
  | zero => simp [marks]
  | succ m ih =>
    rw [Nat.succ_add]
    change true :: (marks m ++ marks n) = true :: marks (m+n)
    rw [ih]

@[simp] theorem marks_len (n : Nat) : (marks n).length = n := List.length_replicate
@[simp] theorem marks_rev (n : Nat) : (marks n).reverse = marks n := List.reverse_replicate
@[simp] theorem marks_zero : marks 0 = [] := rfl

theorem marks_cons (n : Nat) : true :: marks n = marks (n+1) := rfl

def copyTo (b : Bank k) (j : Bank k) : Option (Bool → Bool) := if j=b then some id else none

def move (a b : Bank k) : Block k := all a (copyTo b)

theorem move_run (a b : Bank k) (h : b ≠ a) (s : Store k) :
    (move a b).Run s (3*(s a).length+1) (put (put s a []) b ((s a).reverse ++ s b)) := by
  have e : scanned a (copyTo b) s (s a) [] = put (put s a []) b ((s a).reverse ++ s b) := by
    funext j
    by_cases h₀ : j=a
    · subst j
      simp [put,h.symm]
    · rw [scanned_other _ _ h₀]
      by_cases h₁ : j=b <;> simp [put,copyTo,h₀,h₁]
  exact e ▸ all_run a (copyTo b) s

def clear (a : Bank k) : Block k := all a (fun _ => none)

theorem clear_run (a : Bank k) (s : Store k) :
    (clear a).Run s (3*(s a).length+1) (put s a []) := by
  have e : scanned a (fun _ => none) s (s a) [] = put s a [] := rfl
  exact e ▸ all_run a (fun _ => none) s

def scatter (targets : List (Bank k)) (j : Bank k) : Option (Bool → Bool) :=
  if j ∈ targets then some (fun _ => true) else none

def countInto (a : Bank k) (targets : List (Bank k)) : Block k := all a (scatter targets)

def counted (a : Bank k) (targets : List (Bank k)) (s : Store k) : Store k :=
  fun j => if j=a then [] else if j ∈ targets then marks (s a).length ++ s j else s j

theorem countInto_run (a : Bank k) (targets : List (Bank k)) (s : Store k) :
    (countInto a targets).Run s (3*(s a).length+1) (counted a targets s) := by
  have e : scanned a (scatter targets) s (s a) [] = counted a targets s := by
    funext j
    by_cases ha : j=a
    · simp [ha,counted]
    · rw [scanned_other _ _ ha]
      by_cases hh : j ∈ targets <;> simp [scatter,counted,ha,hh,marks,List.map_const']
  exact e ▸ all_run a (scatter targets) s

@[simp] theorem counted_source (a : Bank k) (ts : List (Bank k)) (s : Store k) :
    counted a ts s a = [] := by simp [counted]

theorem counted_target (a j : Bank k) (ts : List (Bank k)) (s : Store k)
    (ha : j≠a) (h : j ∈ ts) : counted a ts s j = marks (s a).length ++ s j := by simp [counted,ha,h]

theorem counted_untouched (a j : Bank k) (ts : List (Bank k)) (s : Store k)
    (ha : j≠a) (h : j ∉ ts) : counted a ts s j = s j := by simp [counted,ha,h]

end WidthPaper.FinalHard.Blocks

#print axioms WidthPaper.FinalHard.Blocks.scan_run
#print axioms WidthPaper.FinalHard.Blocks.move_run
#print axioms WidthPaper.FinalHard.Blocks.countInto_run
