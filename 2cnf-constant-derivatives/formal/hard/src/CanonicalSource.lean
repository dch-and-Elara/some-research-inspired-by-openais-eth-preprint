import SourceInput

namespace WidthPaper.Emitter

/-- Dense numbers follow the increasing order of original IDs that occur
in the literal list. The declared number of variables is never traversed. -/
def usedIDs (s : SAT3) : List (Fin s.n) :=
  ((s.clauses.flatMap (List.map Literal.index)).dedup).mergeSort
    (fun x y => decide (x.val ≤ y.val))

theorem mem_usedIDs (s : SAT3) {c : List (Literal s.n)} (hc : c ∈ s.clauses)
    {l : Literal s.n} (hl : l ∈ c) : l.index ∈ usedIDs s := by
  unfold usedIDs
  rw [List.mem_mergeSort, List.mem_dedup]
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

def denseIndex (s : SAT3) (i : Fin s.n) (hi : i ∈ usedIDs s) : Fin (usedIDs s).length :=
  ⟨(usedIDs s).idxOf i,List.idxOf_lt_length_of_mem hi⟩

@[simp] theorem denseIndex_get (s : SAT3) (i : Fin s.n) (hi : i ∈ usedIDs s) :
    (usedIDs s).get (denseIndex s i hi) = i := by
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)

def relabelLiteral (s : SAT3) (c : {c // c ∈ s.clauses}) (l : {l // l ∈ c.val}) :
    Literal (usedIDs s).length :=
  ⟨denseIndex s l.val.index (mem_usedIDs s c.property l.property),l.val.sign⟩

def relabelClause (s : SAT3) (c : {c // c ∈ s.clauses}) :
    List (Literal (usedIDs s).length) :=
  c.val.attach.map (relabelLiteral s c)

/-- The only SAT3 fed to the canonical address compiler. Densification
precedes canonical sorting and duplicate/tautology removal in SourceInput. -/
def canonicalDense (s : SAT3) : SAT3 :=
  ⟨(usedIDs s).length, s.clauses.attach.map (relabelClause s), by
    intro c hc
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    simpa [relabelClause] using s.sizeClause d.val d.property⟩

theorem canonicalDense_yes (s : SAT3) : (canonicalDense s).yes ↔ s.yes := by
  constructor
  · rintro ⟨a,ha⟩
    let out : Fin s.n → Bool := fun i =>
      if hi : i ∈ usedIDs s then a (denseIndex s i hi) else false
    refine ⟨out,fun c hc => ?_⟩
    let raw : {c // c ∈ s.clauses} := ⟨c,hc⟩
    have hm : relabelClause s raw ∈ (canonicalDense s).clauses :=
      List.mem_map.mpr ⟨raw,List.mem_attach _ _,rfl⟩
    obtain ⟨l,hl,he⟩ := ha _ hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    exact ⟨j.val,j.property,by
      simpa [out,relabelLiteral,Literal.eval,mem_usedIDs s hc j.property] using he⟩
  · rintro ⟨a,ha⟩
    refine ⟨fun i => a ((usedIDs s).get i),fun c hc => ?_⟩
    obtain ⟨raw,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,hv⟩ := ha raw.val raw.property
    refine ⟨relabelLiteral s raw ⟨l,hl⟩,List.mem_map.mpr ⟨_,List.mem_attach _ _,rfl⟩,?_⟩
    change (a ((usedIDs s).get (denseIndex s l.index (mem_usedIDs s raw.property hl))) == l.sign) = true
    rw [denseIndex_get]
    exact hv

private theorem literal_count (cs : List (List (Literal n)))
    (h : ∀ c ∈ cs, c.length ≤ 3) :
    (cs.flatMap (List.map Literal.index)).length ≤ 3*cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := h c (by simp)
    have hs := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    omega

theorem canonicalDense_count (s : SAT3) :
    (canonicalDense s).n ≤ 3*s.clauses.length := by
  change (usedIDs s).length ≤ 3*s.clauses.length
  unfold usedIDs
  rw [List.length_mergeSort]
  exact (List.dedup_sublist _).length_le.trans (literal_count s.clauses s.sizeClause)

private theorem clause_words_bound (cs : List (List (Literal n))) :
    cs.length ≤ (cs.flatMap (listWord literalWord)).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc : 1 ≤ (listWord literalWord c).length := by
      unfold listWord natWord
      simp
      omega
    simp only [List.flatMap_cons,List.length_cons,List.length_append]
    omega

theorem canonicalDense_count_bits (s : SAT3) :
    (canonicalDense s).n ≤ 3*s.word.length := by
  apply (canonicalDense_count s).trans
  apply Nat.mul_le_mul_left
  have hc := clause_words_bound s.clauses
  change s.clauses.length ≤
    (natWord s.n ++ (natWord s.clauses.length ++ s.clauses.flatMap (listWord literalWord))).length
  simp only [List.length_append]
  omega

theorem canonicalDense_clause_count (s : SAT3) :
    (canonicalDense s).clauses.length = s.clauses.length := by
  simp [canonicalDense]

theorem source_clause_count_bits (s : SAT3) : s.clauses.length ≤ s.word.length := by
  have hc := clause_words_bound s.clauses
  change s.clauses.length ≤
    (natWord s.n ++ (natWord s.clauses.length ++ s.clauses.flatMap (listWord literalWord))).length
  simp only [List.length_append]
  omega

end WidthPaper.Emitter
