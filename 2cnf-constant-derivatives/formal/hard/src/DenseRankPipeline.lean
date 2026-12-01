import DenseQueryPrep
import DenseRankQuery
import DenseInputStream

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.DenseRank

open ReadTwo FinalHard.Blocks

/-- The rank table is built and queried on the physical stacks in the
same composed run. Only the ordered list of surviving keys and the
query field are expected at this entry. -/
def compileAndQuery : Program := DenseTable.prepProgram.then StackLookup.program

private theorem tagged_length (w : Word) : (StackLookup.field w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [StackLookup.field,List.length_cons,ih]; omega

private theorem keys_wire_bound (keys : List Word) (U : Nat)
    (fits : ∀ k ∈ keys, k.length ≤ U) :
    (DenseTable.keyWire keys).length ≤ keys.length*(2*U+1) := by
  induction keys with
  | nil => simp [DenseTable.keyWire]
  | cons k ks ih =>
    have hk := fits k (by simp)
    have hks := ih (fun v hv => fits v (by simp [hv]))
    simp only [DenseTable.keyWire,List.flatMap_cons,List.length_append,List.length_cons,
      Nat.add_mul,Nat.one_mul,tagged_length] at *
    omega

theorem compileAndQuery_runs (keys : List Word) {key : Word} (mem : key ∈ keys)
    (U : Nat) (fits : ∀ k ∈ keys, k.length ≤ U) :
    ∃ t ≤ 14*U+16+4*(keys.length*(2*U+1))+(9*keys.length+7)*keys.length+
        3*(keys.length*(2*U+2*keys.length+2)),
      compileAndQuery.Runs (StackLookup.field key ++ DenseTable.keyWire keys) t
        (true::marks (keys.idxOf key)) := by
  obtain ⟨a,ha,hr⟩ := DenseTable.prepare_query_runs key keys
  obtain ⟨b,hb,hs⟩ := query_runs keys mem U fits
  have hk := fits key mem
  have hw := keys_wire_bound keys U fits
  exact ⟨a+1+b,by omega,.then hr hs⟩

private theorem flatMap_mem_len {A : Type} (f : A → Word) {xs : List A} {x : A} (hx : x ∈ xs) :
    (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp hx with rfl | hin
    · omega
    · have hb := ih hin
      omega

private theorem payload_input_bound (s : SAT3) {c : List (Literal s.n)} (hc : c ∈ s.clauses)
    {l : Literal s.n} (hl : l ∈ c) : (StackHeader.payload l.index.val).length ≤ s.word.length := by
  have h₁ := flatMap_mem_len literalWord hl
  have h₂ := flatMap_mem_len (listWord literalWord) hc
  simp only [literalWord,natWord,List.length_cons,List.length_append,
    List.length_replicate,List.length_nil] at h₁
  simp only [listWord,List.length_append] at h₂
  simp only [StackHeader.payload,SAT3.word,listWord,List.length_append]
  omega

theorem sparseKeys_fit (s : SAT3) :
    (sparseKeys s).length ≤ 3*s.word.length ∧
      ∀ key ∈ sparseKeys s, key.length ≤ s.word.length := by
  constructor
  · simpa only [sparseKeys,List.length_map,CanonicalTrace.source,Emitter.canonicalDense]
      using CanonicalTrace.source_bit_bound s
  · intro key hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    have h := hi
    unfold Emitter.usedIDs at h
    rw [List.mem_mergeSort,List.mem_dedup] at h
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨l,hl,he⟩ := List.mem_map.mp hm
    have hc' : c ∈ CNFTrace.normalized s := hc
    obtain ⟨⟨original,hor,rfl⟩,_⟩ := (CNFTrace.mem_normalized s c).mp hc'
    have hl' : l ∈ original := (CNFTrace.mem_normalizeClause original l).mp hl
    rw [← he]
    exact payload_input_bound s hor hl'

theorem canonical_rank_pipeline (s : SAT3)
    (c : {c // c ∈ (CanonicalTrace.prune s).clauses}) (l : {l // l ∈ c.val}) :
    let key := StackHeader.payload l.val.index.val
    ∃ t ≤ 180*(s.word.length+2)^2,
      compileAndQuery.Runs (StackLookup.field key ++ DenseTable.keyWire (sparseKeys s)) t
        (true::marks (Emitter.relabelLiteral (CanonicalTrace.prune s) c l).index.val) := by
  dsimp only
  let p := CanonicalTrace.prune s
  let keyOf : Fin p.n → Word := fun i => StackHeader.payload i.val
  have hj : Function.Injective keyOf := fun _ _ e => Fin.ext (payload_inj e)
  have hm := Emitter.mem_usedIDs p c.property l.property
  have mem : keyOf l.val.index ∈ sparseKeys s := List.mem_map.mpr ⟨_,hm,rfl⟩
  have idx : (sparseKeys s).idxOf (keyOf l.val.index) =
      (Emitter.relabelLiteral p c l).index.val :=
    idxOf_map keyOf hj (Emitter.usedIDs p) l.val.index
  obtain ⟨hn,hf⟩ := sparseKeys_fit s
  obtain ⟨t,ht,hr⟩ := compileAndQuery_runs (sparseKeys s) mem s.word.length hf
  rw [idx] at hr
  have hmono (m k L : Nat) (h : m ≤ k) :
      14*L+16+4*(m*(2*L+1))+(9*m+7)*m+3*(m*(2*L+2*m+2)) ≤
        14*L+16+4*(k*(2*L+1))+(9*k+7)*k+3*(k*(2*L+2*k+2)) := by
    exact Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ h)) _)
        (Nat.mul_le_mul (by omega) h))
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul h (by omega)))
  have cap (L : Nat) :
      14*L+16+4*((3*L)*(2*L+1))+(9*(3*L)+7)*(3*L)+3*((3*L)*(2*L+2*(3*L)+2)) ≤
        180*(L+2)^2 := by
    have exp : 14*L+16+4*((3*L)*(2*L+1))+(9*(3*L)+7)*(3*L)+3*((3*L)*(2*L+2*(3*L)+2)) =
        177*L^2+65*L+16 := by ring
    have high : 180*(L+2)^2 = 180*L^2+720*L+720 := by ring
    rw [exp,high]
    omega
  exact ⟨t,ht.trans ((hmono _ _ _ hn).trans (cap _)),hr⟩

#print axioms compileAndQuery_runs
#print axioms sparseKeys_fit
#print axioms canonical_rank_pipeline

end WidthPaper.ReductionComplete.DenseRank

