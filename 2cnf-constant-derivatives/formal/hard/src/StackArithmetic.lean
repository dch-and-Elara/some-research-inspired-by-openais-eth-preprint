import StackScans

namespace WidthPaper.FinalHard.Blocks

open Block
set_option autoImplicit false
variable {k : Nat}

def copyAdd (a b tmp : Bank k) : Block k :=
  seq (move a tmp) (countInto tmp [a,b])

theorem copyAdd_run {a b tmp : Bank k} (ab : a≠b) (at_ : a≠tmp) (bt : b≠tmp)
    (s : Store k) (n : Nat) (ha : s a = marks n) (ht : s tmp = []) :
    (copyAdd a b tmp).Run s (6*n+2) (put s b (marks n ++ s b)) := by
  let mid := put (put s a []) tmp ((s a).reverse ++ s tmp)
  have mr : mid tmp = marks n := by simp [mid,ha,ht]
  have ma : mid a = [] := by simp [mid,put,at_]
  have mb : mid b = s b := by simp [mid,put,bt,ab.symm]
  have eq : counted tmp [a,b] mid = put s b (marks n ++ s b) := by
    funext j
    by_cases j₀ : j=tmp
    · subst j
      simp [put,bt.symm,ht]
    by_cases j₁ : j=a
    · subst j
      rw [counted_target _ _ _ _ at_ (by simp),mr,ma,marks_len,put_other _ ab]
      simp [ha]
    by_cases j₂ : j=b
    · subst j
      rw [counted_target _ _ _ _ bt (by simp),mr,mb,marks_len,put_here]
    · rw [counted_untouched _ _ _ _ j₀ (by simp [j₁,j₂])]
      simp [mid,put,j₀,j₁,j₂]
  have h := move_run a tmp at_.symm s
  have h' := countInto_run tmp [a,b] mid
  rw [eq,mr,marks_len] at h'
  rw [show (s a).length=n by rw [ha,marks_len]] at h
  have he : (3*n+1)+(3*n+1) = 6*n+2 := by omega
  exact he ▸ seq_run h h'

def pushMarks (a : Bank k) : Nat → Block k
  | 0 => skip
  | n+1 => seq (changeOne a (.push true)) (pushMarks a n)

theorem pushMarks_run (a : Bank k) (n : Nat) (s : Store k) :
    (pushMarks a n).Run s (2*n+1) (put s a (marks n ++ s a)) := by
  induction n generalizing s with
  | zero => simpa using skip_run s
  | succ n ih =>
    have h := changeOne_run a (.push true) s
    have hh := ih (put s a (true :: s a))
    have he : marks n ++ true :: s a = marks (n+1) ++ s a := by
      rw [← marks_concat n 1,List.append_assoc]
      rfl
    rw [put_here,put_again,he] at hh
    have eq : 2+(2*n+1) = 2*(n+1)+1 := by omega
    exact eq ▸ seq_run h hh

def subtract (a b : Bank k) : Block k :=
  loop (nonempty b) (atom fun _ j => if j=a ∨ j=b then .pop else .keep)

theorem subtract_run {a b : Bank k} (ab : a≠b) (s : Store k) (m n : Nat)
    (ha : s a = marks m) (hb : s b = marks n) :
    (subtract a b).Run s (3*n+1) (put (put s a (marks (m-n))) b []) := by
  induction n generalizing m s with
  | zero =>
    have he : put (put s a (marks (m-0))) b [] = s := by
      rw [Nat.sub_zero,← ha,put_same,← (show s b=[] from hb),put_same]
    rw [he]
    exact loop_done (by simp [nonempty,tops,hb])
  | succ n ih =>
    let mid := put (put s a (marks (m-1))) b (marks n)
    have eq : update (fun j => if j=a ∨ j=b then .pop else .keep) s = mid := by
      funext j
      by_cases h₀ : j=a
      · subst j
        simp [update,mid,put,ab,ha,StackOp.apply,marks]
      by_cases h₁ : j=b
      · subst j
        simp [update,mid,hb,StackOp.apply,marks]
      · simp [update,mid,put,h₀,h₁,StackOp.apply]
    have hi : (atom (fun _ j => if j=a ∨ j=b then .pop else .keep)).Run s 2 mid := by
      rw [← eq]
      exact atom_run _ s
    have out_eq : put (put mid a (marks (m-1-n))) b [] =
        put (put s a (marks (m-(n+1)))) b [] := by
      rw [show m-1-n=m-(n+1) by omega]
      funext j
      by_cases h₀ : j=b
      · simp [put,h₀]
      · by_cases h₁ : j=a <;> simp [put,h₀,h₁,mid]
    have later := ih mid (m-1) (by simp [mid,put,ab]) (by simp [mid])
    rw [out_eq] at later
    have hrun := loop_step (cond := nonempty b) (by simp [nonempty,tops,hb,marks,List.replicate_succ])
      hi later
    have he : 2+(3*n+1)+1 = 3*(n+1)+1 := by omega
    exact he ▸ hrun

def accumulate (a b acc tmp : Bank k) : Block k :=
  loop (nonempty b) (seq (changeOne b .pop) (copyAdd a acc tmp))

theorem accumulate_run {a b acc tmp : Bank k}
    (ab : a≠b) (ac : a≠acc) (at_ : a≠tmp) (bc : b≠acc) (bt : b≠tmp) (ct : acc≠tmp)
    (s : Store k) (m n : Nat) (ha : s a = marks m) (hb : s b = marks n) (ht : s tmp = []) :
    (accumulate a b acc tmp).Run s (n*(6*m+5)+1)
      (put (put s b []) acc (marks (n*m) ++ s acc)) := by
  induction n generalizing s with
  | zero =>
    have he : put (put s b []) acc (marks (0*m) ++ s acc) = s := by
      simp only [Nat.zero_mul,marks_zero,List.nil_append]
      rw [← (show s b=[] from hb),put_same,put_same]
    rw [he]
    simpa using loop_done (B := seq (changeOne b .pop) (copyAdd a acc tmp))
      (cond := nonempty b) (s := s) (by simp [nonempty,tops,hb])
  | succ n ih =>
    let mid := put s b (marks n)
    let post := put mid acc (marks m ++ s acc)
    have r1 : (changeOne b .pop).Run s 2 mid := by
      simpa [mid,hb,StackOp.apply,marks,List.replicate_succ] using changeOne_run b .pop s
    have r2 : (copyAdd a acc tmp).Run mid (6*m+2) post := by
      have h := copyAdd_run ac at_ ct mid m (by simp [mid,put,ab,ha]) (by simp [mid,put,bt.symm,ht])
      simpa [mid,post,put,bc.symm] using h
    have later := ih post (by simp [post,mid,put,ac,ab,ha])
      (by simp [post,mid,put,bc]) (by simp [post,mid,put,ct.symm,bt.symm,ht])
    have out_eq : put (put post b []) acc (marks (n*m) ++ post acc) =
        put (put s b []) acc (marks ((n+1)*m) ++ s acc) := by
      rw [show post acc = marks m ++ s acc by simp [post],Nat.succ_mul,
        ← marks_concat,List.append_assoc]
      funext j
      by_cases h₀ : j=acc
      · simp [put,h₀]
      by_cases h₁ : j=b
      · simp [put,h₁]
      · simp [post,mid,put,h₀,h₁]
    rw [out_eq] at later
    have hrun := loop_step (cond := nonempty b)
      (by simp [nonempty,tops,hb,marks,List.replicate_succ]) (seq_run r1 r2) later
    have he : (2+(6*m+2))+(n*(6*m+5)+1)+1 = (n+1)*(6*m+5)+1 := by
      rw [Nat.succ_mul n (6*m+5)]
      omega
    exact he ▸ hrun

def multiply (a b acc tmp : Bank k) : Block k :=
  seq (accumulate a b acc tmp) (move acc b)

def mulCost (m n : Nat) : Nat := n*(6*m+5)+1 + (3*(n*m)+1)

theorem multiply_run {a b acc tmp : Bank k}
    (ab : a≠b) (ac : a≠acc) (at_ : a≠tmp) (bc : b≠acc) (bt : b≠tmp) (ct : acc≠tmp)
    (s : Store k) (m n : Nat) (ha : s a = marks m) (hb : s b = marks n) (ht : s tmp = [])
    (hz : s acc = []) :
    (multiply a b acc tmp).Run s (mulCost m n) (put s b (marks (n*m))) := by
  let mid := put (put s b []) acc (marks (n*m) ++ s acc)
  have hm : mid acc = marks (n*m) := by simp [mid,hz]
  have hb' : mid b = [] := by simp [mid,put,bc]
  have e : put (put mid acc []) b ((mid acc).reverse ++ mid b) = put s b (marks (n*m)) := by
    rw [hm,hb',marks_rev,List.append_nil]
    funext j
    by_cases h₀ : j=b
    · simp [put,h₀]
    · by_cases h₁ : j=acc
      · simp [put,h₁,hz]
      · simp [mid,put,h₀,h₁]
  have h := move_run acc b bc mid
  rw [e,hm,marks_len] at h
  exact seq_run (accumulate_run ab ac at_ bc bt ct s m n ha hb ht) h

def power (a b acc tmp : Bank k) : Nat → Block k
  | 0 => skip
  | d+1 => seq (power a b acc tmp d) (multiply a b acc tmp)

def powerCost (m n : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => powerCost m n d + mulCost m (n*m^d)

theorem power_run {a b acc tmp : Bank k}
    (ab : a≠b) (ac : a≠acc) (at_ : a≠tmp) (bc : b≠acc) (bt : b≠tmp) (ct : acc≠tmp)
    (s : Store k) (m n d : Nat) (ha : s a = marks m) (hb : s b = marks n) (ht : s tmp = [])
    (hz : s acc = []) :
    (power a b acc tmp d).Run s (powerCost m n d) (put s b (marks (n*m^d))) := by
  induction d with
  | zero => simpa [power,powerCost,← hb] using skip_run s
  | succ d ih =>
    let mid := put s b (marks (n*m^d))
    have h := multiply_run ab ac at_ bc bt ct mid m (n*m^d)
      (by simp [mid,put,ab,ha]) (by simp [mid]) (by simp [mid,put,bt.symm,ht])
      (by simp [mid,put,bc.symm,hz])
    simpa [power,powerCost,mid,Nat.pow_succ,Nat.mul_assoc] using seq_run ih h

def polynomial (a b acc tmp : Bank k) (C d : Nat) : Block k :=
  seq (pushMarks a 2) (seq (pushMarks b C) (power a b acc tmp d))

def polyCost (N C d : Nat) : Nat := 5+(2*C+1+powerCost (N+2) C d)

theorem polynomial_run {a b acc tmp : Bank k}
    (ab : a≠b) (ac : a≠acc) (at_ : a≠tmp) (bc : b≠acc) (bt : b≠tmp) (ct : acc≠tmp)
    (s : Store k) (N C d : Nat) (ha : s a = marks N) (hb : s b = [])
    (hacc : s acc = []) (ht : s tmp = []) :
    (polynomial a b acc tmp C d).Run s (polyCost N C d)
      (put (put s a (marks (N+2))) b (marks (C*(N+2)^d))) := by
  let mid := put s a (marks (N+2))
  let top := put mid b (marks C)
  have h1 := pushMarks_run a 2 s
  have h2 := pushMarks_run b C mid
  have hc : marks 2 ++ s a = marks (N+2) := by rw [ha,marks_concat,Nat.add_comm]
  rw [hc] at h1
  have hmid : mid b = [] := by simp [mid,put,ab.symm,hb]
  rw [hmid,List.append_nil] at h2
  have h3 := power_run ab ac at_ bc bt ct top (N+2) C d
    (by simp [top,mid,put,ab]) (by simp [top])
    (by simp [top,mid,put,bt.symm,at_.symm,ht]) (by simp [top,mid,put,bc.symm,ac.symm,hacc])
  exact seq_run h1 (seq_run h2 (by simpa [top] using h3))

end WidthPaper.FinalHard.Blocks

#print axioms WidthPaper.FinalHard.Blocks.subtract_run
#print axioms WidthPaper.FinalHard.Blocks.copyAdd_run
#print axioms WidthPaper.FinalHard.Blocks.power_run
#print axioms WidthPaper.FinalHard.Blocks.polynomial_run
