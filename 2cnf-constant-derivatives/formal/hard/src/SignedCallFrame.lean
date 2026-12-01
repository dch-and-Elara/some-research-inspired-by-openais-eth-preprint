import SignedMachineScope

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

/-- A fixed workspace call which loads actual data, runs on the isolated
bank frame, appends one designated result and erases the entire frame. -/
def callInstantiated {d k : Nat} (P : Block k) (result temp : Bank k) (dst : Bank d)
    (fields : List (BankPull d k temp)) : Block (d+k+2) :=
  ((pullPlan temp fields).seq (liftBlock (nextBanks d k) P)).seq (extractScratch result temp dst)

def callBound (k U : Nat) : Nat := (3*(k+2)+7)*U + (k+2)+3

theorem callInstantiated_runs {d k : Nat} (P : Block k) (result temp : Bank k) (dst : Bank d)
    (fields : List (BankPull d k temp)) (s : Store d) (q : Store k) (u U : Nat)
    (distinct : result ≠ temp) (finalTemp : q temp = [])
    (run : P.Run (pulledStore fields s (emptyStore k)) u q)
    (cap : pullPlanTime fields s + u ≤ U) :
    ∃ v ≤ callBound k U,
      (callInstantiated P result temp dst fields).Run (twoStores s (emptyStore k)) v
        (twoStores (put s dst (q result++s dst)) (emptyStore k)) := by
  let t := pullPlanTime fields s
  have C := Block.seq_run (pullPlan_runs temp fields s (emptyStore k) rfl) (lift_next_run s run)
  have b : boundedStore q U := fun i => (right_growth C i).trans cap
  obtain ⟨v,hv,D⟩ := extractScratch_runs result temp dst distinct s q finalTemp U b
  have K : (3*(k+2)+7)*U + (k+2)+3 =
      U+(6*U+2+(3*U+1)*(k+2)+1) := by ring
  refine ⟨t+u+v,?_ ,Block.seq_run C D⟩
  have c : t+u ≤ U := cap
  unfold callBound
  rw [K]
  exact Nat.add_le_add c hv

/-- A field lookup is unchanged when the copy plan never targets that bank. -/
theorem pulledStore_lookup_none {d k : Nat} {tmp : Bank k}
    (L : List (BankPull d k tmp)) (s : Store d) (q : Store k) (i : Bank k)
    (different : ∀ f ∈ L, i ≠ f.dst) :
    pulledStore L s q i=q i := by
  induction L generalizing q with
  | nil => rfl
  | cons h hs ih =>
    simp only [pulledStore,List.foldl_cons]
    have E := ih (put q h.dst (s h.src++q h.dst))
      (fun f hf => different f (List.mem_cons_of_mem _ hf))
    rw [show List.foldl (fun p f => put p f.dst (s f.src++p f.dst))
          (put q h.dst (s h.src++q h.dst)) hs i =
          (put q h.dst (s h.src++q h.dst)) i from E]
    exact put_other _ (different h List.mem_cons_self) _

theorem pulledStore_lookup_once {d k : Nat} {tmp : Bank k}
    (pre post : List (BankPull d k tmp)) (f : BankPull d k tmp)
    (s : Store d) (q : Store k)
    (before : ∀ a ∈ pre, f.dst ≠ a.dst) (after : ∀ a ∈ post, f.dst ≠ a.dst) :
    pulledStore (pre++f::post) s q f.dst = s f.src++q f.dst := by
  rw [show pulledStore (pre++f::post) s q =
      pulledStore post s (put (pulledStore pre s q) f.dst (s f.src++pulledStore pre s q f.dst)) by
    unfold pulledStore
    rw [List.foldl_append,List.foldl_cons]]
  rw [pulledStore_lookup_none post s _ f.dst after,put_here,
    pulledStore_lookup_none pre s q f.dst before]

#print axioms callInstantiated_runs
#print axioms pulledStore_lookup_once
end WidthPaper.ReductionComplete.Normalize
