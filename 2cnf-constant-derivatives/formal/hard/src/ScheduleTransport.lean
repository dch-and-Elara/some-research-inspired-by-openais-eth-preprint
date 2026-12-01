import AddressExcludesEndpoint

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire

/-- A route copies the source, replacing the destination and restoring the scratch bank. -/
structure BankRoute {k : Nat} (scratch : Bank k) where
  src : Bank k
  dst : Bank k
  distinct : src ≠ dst
  srcScratch : src ≠ scratch
  dstScratch : dst ≠ scratch

def routeBlock {k : Nat} (scratch : Bank k) (rs : List (BankRoute scratch)) : Block k :=
  rs.foldr (fun r rest => (assignBank r.src r.dst scratch).seq rest) Block.skip

def routeStore {k : Nat} {scratch : Bank k} (rs : List (BankRoute scratch)) (s : Store k) : Store k :=
  rs.foldl (fun q r => put q r.dst (q r.src)) s

def routeTime {k : Nat} {scratch : Bank k} (rs : List (BankRoute scratch)) (s : Store k) : Nat :=
  match rs with
  | [] => 1
  | r::rest => 3*(s r.dst).length+1+(6*(s r.src).length+2)+
      routeTime rest (put s r.dst (s r.src))

theorem routeBlock_runs {k : Nat} (scratch : Bank k) (rs : List (BankRoute scratch))
    (s : Store k) (empty : s scratch = []) :
    (routeBlock scratch rs).Run s (routeTime rs s) (routeStore rs s) := by
  induction rs generalizing s with
  | nil => exact Block.skip_run s
  | cons r rs ih =>
    have keep : put s r.dst (s r.src) scratch = [] :=
      (put_other _ r.dstScratch.symm _).trans empty
    exact Block.seq_run
      (assignBank_runs r.src r.dst scratch r.distinct r.srcScratch r.dstScratch s empty)
      (ih _ keep)

def boundedStore {k : Nat} (s : Store k) (M : Nat) : Prop := ∀ j, (s j).length ≤ M

theorem boundedStore.put {k : Nat} {s : Store k} {M : Nat} (bound : boundedStore s M)
    (j : Bank k) (w : Word) (hw : w.length ≤ M) : boundedStore (put s j w) M := by
  intro i
  by_cases eq : i = j
  · subst i
    simpa only [put_here] using hw
  · rw [put_other _ eq]
    exact bound i

theorem routeTime_bound {k : Nat} {scratch : Bank k} (rs : List (BankRoute scratch))
    (s : Store k) (M : Nat) (b : boundedStore s M) :
    routeTime rs s ≤ (9*M+3)*rs.length+1 := by
  induction rs generalizing s with
  | nil => simp [routeTime]
  | cons r rs ih =>
    have t := ih _ (b.put r.dst (s r.src) (b r.src))
    have h₁ := b r.src
    have h₂ := b r.dst
    simp only [routeTime,List.length_cons,Nat.mul_succ]
    omega

def eraseBanks {k : Nat} (ks : List (Bank k)) : Block k :=
  ks.foldr (fun j rest => (clear j).seq rest) Block.skip

def erasedStore {k : Nat} (ks : List (Bank k)) (s : Store k) : Store k :=
  ks.foldl (fun q j => put q j []) s

theorem erasedStore_at {k : Nat} (ks : List (Bank k)) (s : Store k) (j : Bank k) :
    erasedStore ks s j = if j ∈ ks then [] else s j := by
  induction ks generalizing s with
  | nil => rfl
  | cons a ks ih =>
    change erasedStore ks (put s a []) j = _
    rw [ih]
    by_cases h : j ∈ ks
    · simp [h]
    · by_cases e : j = a
      · subst j
        simp [h,put_here]
      · simp [h,e,put_other]

theorem eraseBanks_runs {k : Nat} (ks : List (Bank k)) (s : Store k) (M : Nat)
    (b : boundedStore s M) :
    ∃ t ≤ (3*M+1)*ks.length+1, (eraseBanks ks).Run s t (erasedStore ks s) := by
  induction ks generalizing s with
  | nil => exact ⟨1,by simp,Block.skip_run s⟩
  | cons a ks ih =>
    obtain ⟨t,ht,rest⟩ := ih (put s a []) (b.put a [] (Nat.zero_le M))
    refine ⟨3*(s a).length+1+t,?_,Block.seq_run (clear_run a s) rest⟩
    have len := b a
    simp only [List.length_cons,Nat.mul_succ]
    omega

def blankBanks {d : Nat} : Block d := eraseBanks (List.finRange (d+2))

theorem blankBanks_runs {d : Nat} (s : Store d) (M : Nat) (b : boundedStore s M) :
    ∃ t ≤ (3*M+1)*(d+2)+1, (blankBanks : Block d).Run s t (fun _ => []) := by
  obtain ⟨t,ht,h⟩ := eraseBanks_runs (List.finRange (d+2)) s M b
  have e : erasedStore (List.finRange (d+2)) s = fun _ => [] := by
    funext j
    rw [erasedStore_at,if_pos (List.mem_finRange j)]
  rw [e] at h
  exact ⟨t,by simpa only [List.length_finRange] using ht,h⟩

theorem boundedTwoStores {a b : Nat} {s : Store a} {t : Store b} {M : Nat}
    (hs : boundedStore s M) (ht : boundedStore t M) : boundedStore (twoStores s t) M := by
  intro j
  unfold twoStores
  split
  · exact hs _
  · exact ht _

#print axioms routeBlock_runs
#print axioms blankBanks_runs

end WidthPaper.ReductionComplete.Normalize
