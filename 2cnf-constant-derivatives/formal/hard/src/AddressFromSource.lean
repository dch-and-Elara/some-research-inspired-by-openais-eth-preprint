import AddressNormalizeStream

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def sourceRankRows (s : SAT3) : List (List RankedLiteral) :=
  (s.clauses.filter fun c => !CNFTrace.tautological c).map fun c =>
      c.map fun l => (l.sign,(Emitter.usedIDs (CanonicalTrace.prune s)).idxOf l.index)

theorem sourceRankRows_small (s : SAT3) (c : List RankedLiteral) (h : c ∈ sourceRankRows s) :
    c.length ≤ 3 := by
  obtain ⟨raw,rawmem,rfl⟩ := List.mem_map.mp h
  rw [List.length_map]
  exact s.sizeClause raw (List.mem_filter.mp rawmem).1

theorem sourceRankRows_rank (s : SAT3) (c : List RankedLiteral) (h : c ∈ sourceRankRows s)
    (l : RankedLiteral) (hl : l ∈ c) : l.2 ≤ 3*s.word.length := by
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
  change (Emitter.usedIDs (CanonicalTrace.prune s)).idxOf v.index ≤ _
  exact List.idxOf_le_length.trans (CanonicalTrace.source_bit_bound s)

theorem rankSource_wire (s : SAT3) :
    s.clauses.flatMap (chosenDenseClause s) = rankRowsWord (sourceRankRows s) := by
  simpa only [sourceRankRows,rankRowsWord,List.flatMap_map,Function.comp_def]
    using rankSource_repr s

private def finishLocal : Block 12 := normalizeRankedStream.seq (move 13 1)

def localNormalizeProgram : Program := .primitive finishLocal.machine

theorem localNormalizeProgram_runs (cs : List (List RankedLiteral))
    (cap : ∀ c ∈ cs, c.length ≤ 3) (U : Nat)
    (limit : ∀ c ∈ cs, ∀ l ∈ c, l.2 ≤ U) :
    ∃ t ≤ 4*((200+1400*U+5601)*(rankRowsWord cs).length+1)+1,
      localNormalizeProgram.Runs (rankRowsWord cs) t (rankRowsWord (cs.map canonicalLits)) := by
  let raw := rankRowsWord cs
  let W := rankRowsWord (cs.map canonicalLits)
  obtain ⟨a,ha,first⟩ := normalizeRankedStream_runs cs cap [] U limit
  have first' : normalizeRankedStream.Run (clauseState raw []) a (clauseState [] W.reverse) := by
    simpa only [W,rankRowsWord,List.append_nil] using first
  have max := grow_on_bank first' 13
  have wsize : W.length ≤ a := by
    change W.reverse.length ≤ [].length+a at max
    simpa only [List.length_reverse,List.length_nil,Nat.zero_add] using max
  let mid := clauseState [] W.reverse
  have last := move_run (k:=12) 13 1 (by decide) mid
  rw [show mid 13 = W.reverse from rfl,show mid 1 = [] from rfl,
    List.length_reverse,List.reverse_reverse,List.append_nil] at last
  have run := Block.seq_run first' last
  have init : finishLocal.machine.initial raw = ⟨finishLocal.entry,clauseState raw []⟩ := by
    unfold Machine.initial
    apply congrArg (fun st : Store 12 => (⟨finishLocal.entry,st⟩ : Frame finishLocal.machine))
    funext j
    fin_cases j <;> rfl
  refine ⟨a+(3*W.length+1),by omega,.primitive ?_⟩
  rw [init]
  simpa only [put_here] using run.physical

def localNormalizeSource : Machine :=
  flatten ((Program.primitive rankSourceMachine).then localNormalizeProgram)

def localNormalizeCost (L : Nat) : Nat :=
  rankSourceCost L+1+4*((200+1400*(3*L)+5601)*rankSourceCost L+1)+1

theorem localNormalizeSource_runs (s : SAT3) :
    ∃ t ≤ localNormalizeCost s.word.length,
      localNormalizeSource.Runs (localNormalizeSource.initial s.word) t
        (rankRowsWord ((sourceRankRows s).map canonicalLits)) := by
  obtain ⟨a,ha,incoming⟩ := rankSourceMachine_runs s
  rw [rankSource_wire] at incoming
  obtain ⟨frame, physical, out⟩ := primitive_frame incoming
  have fit := grow_on_bank physical 1
  change (frame 1).length ≤ ((rankSourceMachine.initial s.word).stack 1).length+a at fit
  rw [out,show (rankSourceMachine.initial s.word).stack 1 = [] from rfl,
    List.length_nil,Nat.zero_add] at fit
  obtain ⟨b,hb,normalize⟩ := localNormalizeProgram_runs (sourceRankRows s)
    (sourceRankRows_small s) (3*s.word.length) (sourceRankRows_rank s)
  have pipe := Program.Runs.then (.primitive incoming) normalize
  obtain ⟨t,ht,run⟩ := flatten_runs pipe
  have inc := Nat.mul_le_mul_left (200+1400*(3*s.word.length)+5601) (fit.trans ha)
  exact ⟨t,by unfold localNormalizeCost; omega,run⟩

#print axioms localNormalizeSource_runs

end WidthPaper.ReductionComplete.Normalize

