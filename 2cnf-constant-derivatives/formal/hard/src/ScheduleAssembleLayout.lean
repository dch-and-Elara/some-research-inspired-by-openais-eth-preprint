import ScheduleAssembleFields
import ScheduleLayoutSerialize
import SchedulePositiveSorted
import TailDecode

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail Emitter

open private WidthPaper.ReductionComplete.Normalize.fieldSourceWord
  WidthPaper.ReductionComplete.Normalize.fieldSourceTime WidthPaper.ReductionComplete.Normalize.fieldSourceCorrect
  WidthPaper.ReductionComplete.Normalize.fieldAssemblyStore from ScheduleAssembleFields
open private WidthPaper.ReductionComplete.Normalize.literalScalars from SchedulePathSerialize

def layoutFieldSources {d : Nat} (vertices budget clauses clauseWord bags bagWord : Bank d) :
    List (FieldSource d) :=
  [.number vertices,.number budget,.number clauses,.reversed clauseWord,.number bags,.reversed bagWord]

theorem layoutFieldWord_exact {g : RawLayout} {x : PathInstance} (h : g.toInstance = some x) :
    scalarStream (pathScalars x) =
      scalarRecord (.inr g.n)++scalarRecord (.inr g.k)++
      scalarRecord (.inr g.edges.toList.length)++clauseFields g.edges.toList++
      scalarRecord (.inr g.bags.toList.length)++bagTable g.bags.toList := by
  obtain ⟨n,k,cs,bs⟩ := layout_fields_of_decode h
  simp only [pathScalars,← n,← k,← cs,← bs,List.length_map,
    clauseFields,bagTable,bagRecord,vertexRecords,scalarStream,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.flatMap_map,List.map_map,Function.comp_def,List.append_assoc,List.append_nil]
  simp only [List.flatMap_assoc,List.flatMap_cons,List.flatMap_map,List.flatMap_nil,List.append_nil,
    WidthPaper.ReductionComplete.Normalize.literalScalars,List.cons_append,List.nil_append,rawPair,rawLiteral]

/-- The field assembler consumes the actual count registers as well as
the checked clause and bag tapes. It writes a word ready for bit-level
serialization of the same finite decoded layout. -/
theorem assembleLayoutFields_runs {d : Nat} (s : Store d) (vertices budget clauses clauseWord bags bagWord : Bank d)
    {g : RawLayout} {x : PathInstance} (h : g.toInstance = some x) (M : Nat) (cap : boundedStore s M)
    (nv : s vertices = marks g.n) (nk : s budget = marks g.k) (nc : s clauses = marks g.edges.toList.length)
    (nb : s bags = marks g.bags.toList.length)
    (cv : s clauseWord = (clauseFields g.edges.toList).reverse)
    (bv : s bagWord = (bagTable g.bags.toList).reverse) :
    ∃ t ≤ 80*M+41,
      (assembleFieldSources (layoutFieldSources vertices budget clauses clauseWord bags bagWord)).Run
        (twoStores s (fun _ : Bank 12 => [])) t
        (twoStores s (WidthPaper.ReductionComplete.Normalize.fieldAssemblyStore (scalarStream (pathScalars x)).reverse)) := by
  let plan := layoutFieldSources vertices budget clauses clauseWord bags bagWord
  have correct : ∀ f ∈ plan, WidthPaper.ReductionComplete.Normalize.fieldSourceCorrect s f := by
    intro f hf
    simp only [plan,layoutFieldSources,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [WidthPaper.ReductionComplete.Normalize.fieldSourceCorrect,nv,nk,nc,nb,marks_len]
  have run := assembleFieldSources_runs s plan [] correct
  have fmt : (plan.flatMap (WidthPaper.ReductionComplete.Normalize.fieldSourceWord s)) = scalarStream (pathScalars x) := by
    rw [layoutFieldWord_exact h]
    simp only [plan,layoutFieldSources,List.flatMap_cons,List.flatMap_nil,WidthPaper.ReductionComplete.Normalize.fieldSourceWord,
      nv,nk,nc,nb,cv,bv,marks_len,List.reverse_reverse,List.append_nil,List.append_assoc]
  rw [fmt,List.append_nil] at run
  have empty : WidthPaper.ReductionComplete.Normalize.fieldAssemblyStore [] = fun _ : Bank 12 => [] := by
    funext j
    fin_cases j <;> rfl
  rw [empty] at run
  refine ⟨_,?_,run⟩
  have v := cap vertices
  have k := cap budget
  have c := cap clauses
  have b := cap bags
  have wa := cap clauseWord
  have wb := cap bagWord
  simp only [plan,layoutFieldSources,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    WidthPaper.ReductionComplete.Normalize.fieldSourceTime]
  omega

#print axioms layoutFieldWord_exact
#print axioms assembleLayoutFields_runs

end WidthPaper.ReductionComplete.Normalize

