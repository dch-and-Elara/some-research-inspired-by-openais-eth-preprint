import DenseTable
import ReadTwoCanonicalDigits
import CanonicalTraceIntegration

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.DenseRank

open ReadTwo

/-- Store the ordered sparse IDs as binary keys. The only unary values
are dense positions, bounded by the number of surviving literals. -/
abbrev rankRows := DenseTable.rows

private theorem lookup_rows (keys : List Word) {key : Word} (h : key ∈ keys) (j : Nat) :
    StackLookup.lookup key (rankRows keys j) = some (List.replicate (j+keys.idxOf key) true) := by
  induction keys generalizing j with
  | nil => simp at h
  | cons k ks ih =>
    by_cases e : key = k
    · subst k
      simp [StackLookup.lookup,rankRows,DenseTable.rows,FinalHard.Blocks.marks]
    · have mem := (List.mem_cons.mp h).resolve_left e
      have ne : (k == key) = false := beq_eq_false_iff_ne.mpr (Ne.symm e)
      simp only [rankRows,DenseTable.rows,StackLookup.lookup,if_neg e,List.idxOf_cons,ne,Bool.cond_false]
      rw [ih mem]
      congr 2
      omega

private theorem field_length (w : Word) : (StackLookup.field w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons bit tail ih =>
    simp only [StackLookup.field,List.length_cons,ih]
    omega

private theorem table_bound (keys : List Word) (j cap : Nat)
    (h : ∀ key ∈ keys, key.length ≤ cap) :
    ((rankRows keys j).flatMap StackLookup.record).length ≤
      keys.length*(2*cap+2*(j+keys.length)+2) := by
  induction keys generalizing j with
  | nil => simp [rankRows,DenseTable.rows]
  | cons key keys ih =>
    have hk := h key (by simp)
    have hs := ih (j+1) (fun k hm => h k (by simp [hm]))
    simp only [rankRows,DenseTable.rows,List.flatMap_cons,StackLookup.record,List.length_append,field_length,
      FinalHard.Blocks.marks_len,List.length_cons]
    let mass := 2*cap+2*(j+(keys.length+1))+2
    have rest : ((rankRows keys (j+1)).flatMap StackLookup.record).length ≤ keys.length*mass := by
      dsimp only [mass]
      simpa only [Nat.add_right_comm j 1 keys.length,Nat.add_assoc] using hs
    change (2*key.length+1)+(2*j+1)+((rankRows keys (j+1)).flatMap StackLookup.record).length ≤
      (keys.length+1)*mass
    rw [Nat.add_mul,Nat.one_mul]
    have one : (2*key.length+1)+(2*j+1) ≤ mass := by dsimp [mass]; omega
    omega

/-- This query stage charges every bit of the actual table and the key.
It uses the already checked finite-control record scanner. -/
theorem query_runs (keys : List Word) {key : Word} (mem : key ∈ keys)
    (U : Nat) (bound : ∀ k ∈ keys, k.length ≤ U) :
    ∃ t ≤ 3*(2*U+1+keys.length*(2*U+2*keys.length+2))+4,
      StackLookup.program.Runs (StackLookup.inputWord key (rankRows keys 0)) t
        (true::List.replicate (keys.idxOf key) true) := by
  obtain ⟨t,ht,hr⟩ := StackLookup.program_runs key (rankRows keys 0)
  rw [lookup_rows keys mem] at hr
  have size := table_bound keys 0 U bound
  have hkey := bound key mem
  simp only [StackLookup.inputWord,List.length_append,field_length,Nat.zero_add] at ht size
  refine ⟨t,by omega,?_⟩
  simpa only [StackLookup.outputWord,Nat.zero_add] using hr

theorem payload_inj : Function.Injective StackHeader.payload := by
  intro a b eq
  have h := congrArg (readDigits 0) eq
  simpa only [StackHeader.payload,toDigits_read] using h

theorem idxOf_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (inj : Function.Injective f) (keys : List α) (k : α) :
    (keys.map f).idxOf (f k) = keys.idxOf k := by
  induction keys with
  | nil => rfl
  | cons a keys ih =>
    by_cases e : k = a
    · subst a
      simp
    · have n : f k ≠ f a := fun h => e (inj h)
      simp only [List.map_cons,List.idxOf_cons,beq_eq_false_iff_ne.mpr (Ne.symm e),beq_eq_false_iff_ne.mpr (Ne.symm n),Bool.cond_false,ih]

def sparseKeys (s : SAT3) : List Word :=
  (Emitter.usedIDs (CanonicalTrace.prune s)).map (fun i => StackHeader.payload i.val)

/-- The selected record's unary position is the actual canonical dense
number of this surviving literal, including after tautology pruning. -/
theorem canonical_literal_query (s : SAT3)
    (c : {c // c ∈ (CanonicalTrace.prune s).clauses}) (l : {l // l ∈ c.val}) :
    let keys := sparseKeys s
    let key := StackHeader.payload l.val.index.val
    let U := (keys.map List.length).foldl max 0
    ∃ t ≤ 3*(2*U+1+keys.length*(2*U+2*keys.length+2))+4,
      StackLookup.program.Runs (StackLookup.inputWord key (rankRows keys 0)) t
        (true::List.replicate (Emitter.relabelLiteral (CanonicalTrace.prune s) c l).index.val true) := by
  dsimp only
  let p := CanonicalTrace.prune s
  let keyOf : Fin p.n → Word := fun i => StackHeader.payload i.val
  have hj : Function.Injective keyOf := fun _ _ e => Fin.ext (payload_inj e)
  have hm := Emitter.mem_usedIDs p c.property l.property
  have mem : keyOf l.val.index ∈ sparseKeys s := List.mem_map.mpr ⟨_,hm,rfl⟩
  have idx := idxOf_map keyOf hj (Emitter.usedIDs p) l.val.index
  have idx' : (sparseKeys s).idxOf (keyOf l.val.index) =
      (Emitter.relabelLiteral p c l).index.val := idx
  have maxBound (ws : List Nat) (j u : Nat) (hu : u ∈ ws) : u ≤ ws.foldl max j := by
    induction ws generalizing j with
    | nil => simp at hu
    | cons k ks ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hu with rfl | hu
      · have lower (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
          induction xs generalizing a with
          | nil => rfl
          | cons b bs ih' => exact (le_max_left a b).trans (ih' _)
        exact (le_max_right _ _).trans (lower _ _)
      · exact ih _ hu
  obtain ⟨t,ht,hr⟩ := query_runs (sparseKeys s) mem _ (fun k hk =>
    maxBound _ _ _ (List.mem_map_of_mem hk))
  rw [idx'] at hr
  exact ⟨t,ht,hr⟩

#print axioms query_runs
#print axioms canonical_literal_query

end WidthPaper.ReductionComplete.DenseRank

