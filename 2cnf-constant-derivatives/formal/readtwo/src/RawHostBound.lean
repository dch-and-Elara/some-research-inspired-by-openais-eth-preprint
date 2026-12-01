import HostPluck

namespace WidthPaper.ReadTwo.Complete.HostMachine
open BodyMachine (signedStream signedClause signedField)
set_option autoImplicit false

private theorem fieldSize (w : Word) : (StackLookup.field w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [StackLookup.field,ih]; omega

private theorem projectionSize (cs : List NumClause) :
    (Scan.rowStream (cs.map slots)).length ≤ (signedStream cs).length+cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have row : (Scan.rowWord (slots c)).length ≤ (signedClause c).length+1 := by
      obtain _ | ⟨l,_ | ⟨r,ls⟩⟩ := c <;>
        simp [slots,Scan.rowWord,Scan.slotWord,signedClause,signedField]
      omega
    simp only [Scan.rowStream,signedStream,List.map_cons,List.flatMap_cons,List.length_append,
      List.length_cons] at ih ⊢
    omega

theorem sublist_size {cs ds : List NumClause} (h : cs.Sublist ds) :
    (signedStream cs).length ≤ (signedStream ds).length := (h.flatMap signedClause).length_le

theorem charge_to_raw (x : Raw2CNF) (key : Word) (cs : List NumClause)
    (sub : cs.Sublist (x.clauses.map (List.map recordOf)))
    (used : key ∈ keysOf (x.clauses.map (List.map recordOf))) :
    ∃ t ≤ 1400*(x.word.length+1), ∃ g, StackSteps machine (start key cs) t g ∧
      match pluck (containsId key) cs with
      | none => g = cfg (label 2 13) (cut (StableCut.frame 13 (signedStream cs) [] [] [] []).stack)
      | some (cl,rest) => g = cfg (label 2 12) (cut (StableCut.frame 12 (signedStream rest) [] [] [] (signedClause cl)).stack) := by
  let ds := x.clauses.map (List.map recordOf)
  have body : (x.clauses.flatMap (listWord literalWord)).length ≤ x.word.length := by
    simp only [Raw2CNF.word,listWord,List.length_append]
    omega
  have sz : (signedStream ds).length ≤ 2*x.word.length :=
    (BodyMachine.signedStream_length _).trans (Nat.mul_le_mul_left _ body)
  have clSize (xs : List NumClause) : xs.length ≤ (signedStream xs).length := by
    induction xs with
    | nil => rfl
    | cons c cs ih =>
      simp only [signedStream,List.flatMap_cons,List.length_cons,List.length_append,signedClause] at ih ⊢
      simp only [List.length_nil]
      omega
  have literal (l : NumLiteral) (c : NumClause) (h : l ∈ c) : l.2.length ≤ (signedClause c).length := by
    have f := List.Sublist.length_le ((List.singleton_sublist.mpr h).flatMap signedField)
    simp [signedClause,signedField] at f ⊢
    omega
  have kid : key.length ≤ (signedStream ds).length := by
    change key ∈ ds.flatMap (List.map Prod.snd) at used
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp used
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    have f := List.Sublist.length_le ((List.singleton_sublist.mpr hc).flatMap signedClause)
    simpa [signedStream] using (literal l c hl).trans (by simpa using f : (signedClause c).length ≤ (ds.flatMap signedClause).length)
  have arity : ∀ c ∈ cs, c.length ≤ 2 := by
    intro c hc
    obtain ⟨orig,hm,rfl⟩ := List.mem_map.mp (sub.subset hc)
    simpa using x.arity orig hm
  obtain ⟨t,ht,g,steps,post⟩ := findRemove key cs arity
  refine ⟨t,?_,g,steps,post⟩
  have hcs := sublist_size sub
  have cnt := clSize cs
  have proj := projectionSize cs
  simp only [Scan.setup,List.length_append,fieldSize] at ht
  change (signedStream cs).length ≤ (signedStream ds).length at hcs
  omega

#print axioms charge_to_raw
end WidthPaper.ReadTwo.Complete.HostMachine
