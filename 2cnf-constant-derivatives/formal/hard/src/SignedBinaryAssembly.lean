import SignedBinaryRowStream
import TailWord

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize.SignedBinary
open FinalHard.Blocks StackWire ReadTwo Emitter FinalTail

private theorem unmap {α β : Type} (f : α → β) (p : β → Option α)
    (exactValue : ∀ a, p (f a) = some a) (xs : List α) :
    (xs.map f).mapM p = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons,exactValue,ih]

open private WidthPaper.Emitter.finiteLiteral from FunctionalEmitter in
private theorem decodePair {n : Nat} (p : Literal n × Literal n) :
    decodeEdge n (rawPair p) = some p := by
  rcases p with ⟨⟨a,s⟩,⟨b,t⟩⟩
  simp [decodeEdge,rawPair,rawLiteral,WidthPaper.Emitter.finiteLiteral,a.isLt,b.isLt]

theorem decodeCanonicalLayout (x : PathInstance) : (rawLayoutOf x).toInstance = some x := by
  rcases x with ⟨n,es,k,bs⟩
  let idback (v : Fin n) : decodeID n v.val = some v := by simp [decodeID,v.isLt]
  have edge := unmap _ _ (@decodePair n) es
  have bags := unmap (List.map (@Fin.val n)) (List.mapM (decodeID n)) (unmap _ _ idback) bs
  change (do
    let E ← (es.map rawPair).mapM (decodeEdge n)
    let B ← (bs.map (List.map Fin.val)).mapM (List.mapM (decodeID n))
    pure (⟨n,E,k,B⟩ : PathInstance)) = _
  simp [edge,bags]

theorem outputRows_exact (es : List RawEdge) : outputRows es = clauseFields es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change rowTokens e ++ outputRows es = _
    rw [ih]
    simp [rowTokens,literalTokens,clauseFields,scalarStream,List.append_assoc]

theorem inputRows_exact (x : PathInstance) :
    inputRows (x.clauses.map rawPair) = numericCNFWire (rawPathClauses x) := by
  simp [inputRows,rawPathClauses,List.map_map,Function.comp_def,rawPair,rawLiteral]

/-- Consume a read-only reverse numeric clause tape into fresh registers. -/
def castAfter {d : Nat} (src : Bank d) : Block (d+4) :=
  (pullBackward src (0 : Bank 2) 2 3).seq (liftBlock (nextBanks d 2) transRows)

theorem castAfter_runs {d : Nat} (s : Store d) (src : Bank d) (es : List RawEdge)
    (raw : s src = (inputRows es).reverse) :
    ∃ t ≤ 17*(s src).length+4, (castAfter src).Run (twoStores s (emptyStore 2)) t
      (twoStores s (castStore [] (outputRows es).reverse es.length)) := by
  have A := pullBackward_runs src (0 : Bank 2) 2 3 (by decide) (by decide)
    s (emptyStore 2) rfl rfl
  rw [raw,List.length_reverse,List.reverse_reverse,show emptyStore 2 0 = [] from rfl,List.append_nil] at A
  have entrance : put (emptyStore 2) 0 (inputRows es) = castStore (inputRows es) [] 0 := by
    funext j; fin_cases j <;> rfl
  rw [entrance] at A
  obtain ⟨t,ht,B⟩ := transRows_runs es 0 []
  rw [List.append_nil,Nat.zero_add] at B
  exact ⟨_,by rw [raw,List.length_reverse]; omega,Block.seq_run A (lift_next_run s B)⟩

abbrev withRows {d : Nat} (B : Block d) (tab : Bank d) : Block (d+4) :=
  (liftBlock (firstBanks d 2) B).seq (castAfter tab)

def assembled {d : Nat} (B : Block d) (vertices k tab bags bagTape : Bank d) : Block (d+4+14) :=
  let emb := firstBanks d 2
  let row := nextBanks d 2
  (liftBlock (firstBanks (d+4) 12) (withRows B tab)).seq
    (assembleFieldSources (layoutFieldSources (emb vertices) (emb k) (row 2) (row 1)
      (emb bags) (emb bagTape)))

def toWord {d : Nat} (B : Block d) (n k tab bags bagTape : Bank d) : Machine :=
  serializeReversedLayoutBlock (assembled B n k tab bags bagTape) (nextBanks (d+4) 12 8)

def fieldsBound (L T : Nat) : Nat :=
  let q := T+17*(L+T)+4
  q+(80*(L+q)+41)

def timeBound (L T : Nat) : Nat := serializeProducedBudget (7*fieldsBound L T+2)

theorem timeBound_poly {f : Nat → Nat} (h : StepPolynomial f) :
    StepPolynomial (fun L => timeBound L (f L)) := by
  let c := StepPolynomial.constant
  let id := StepPolynomial.identity
  let q := (h.add ((c 17).mul (id.add h))).add (c 4)
  let u := q.add (((c 80).mul (id.add q)).add (c 41))
  exact serializeProducedBudget_poly (((c 7).mul u).add (c 2))

open private WidthPaper.ReductionComplete.Normalize.fieldAssemblyStore from ScheduleAssembleFields in
set_option maxRecDepth 4096 in
/-- Same execution theorem. B is a fixed physical producer on raw input w, not an oracle.
Its five measured banks are consumed here: signed numeric rows are tagged and counted,
then all physical fields, including the ordered decomposition, are written to x.word. -/
theorem toWord_runs {d : Nat} (B : Block d) (n k tab bags bagTape : Bank d) (w : Word)
    (x : PathInstance) (u T : Nat) (s : Store d)
    (cost : u ≤ T) (R : B.Run (B.machine.initial w).stack u s)
    (nVal : s n = marks x.n) (kVal : s k = marks x.budget)
    (rowVal : s tab = (numericCNFWire (rawPathClauses x)).reverse)
    (bagCnt : s bags = marks x.bags.length)
    (bagVal : s bagTape = (bagTable (numericBags x)).reverse) :
    ∃ t ≤ timeBound w.length T,
      (toWord B n k tab bags bagTape).Runs ((toWord B n k tab bags bagTape).initial w) t x.word := by
  let edges := x.clauses.map rawPair
  have raw : s tab = (inputRows edges).reverse := by rw [show inputRows edges = _ from inputRows_exact x,rowVal]
  obtain ⟨v,hv,A⟩ := castAfter_runs s tab edges raw
  let Q := twoStores s (castStore [] (outputRows edges).reverse edges.length)
  have left := lift_first_run (emptyStore 2) R
  change (liftBlock (firstBanks d 2) B).Run
    (twoStores (B.machine.initial w).stack (fun _ : Bank 2 => [])) u (twoStores s (emptyStore 2)) at left
  rw [twoStores_initial B (withRows B tab) w] at left
  have first : (withRows B tab).Run ((withRows B tab).machine.initial w).stack (u+v) Q := Block.seq_run left A
  let q := T+17*(w.length+T)+4
  have pre : u+v ≤ q := by
    have l := bankLength_from_raw R tab
    dsimp only [q]
    omega
  let g := rawLayoutOf x
  have bound : boundedStore Q (w.length+q) := fun j =>
    (bankLength_from_raw first j).trans (Nat.add_le_add_left pre w.length)
  have word : Q (nextBanks d 2 1) = (clauseFields g.edges.toList).reverse := by
    rw [show Q (nextBanks d 2 1) = (outputRows edges).reverse from (twoStores_right ..).trans rfl,
      outputRows_exact]
    rfl
  obtain ⟨t,ht,C⟩ := @assembleLayoutFields_runs (d+4) Q
    (firstBanks d 2 n) (firstBanks d 2 k) (nextBanks d 2 2) (nextBanks d 2 1)
    (firstBanks d 2 bags) (firstBanks d 2 bagTape) g x (decodeCanonicalLayout x) (w.length+q) bound
    ((twoStores_left ..).trans nVal) ((twoStores_left ..).trans kVal)
    ((twoStores_right ..).trans rfl)
    ((twoStores_left ..).trans (by simpa [g,rawLayoutOf] using bagCnt))
    word ((twoStores_left ..).trans bagVal)
  have L := @lift_first_run (d+4) 12 (withRows B tab) _ Q (u+v) (emptyStore 12) first
  change (liftBlock (firstBanks (d+4) 12) (withRows B tab)).Run
    (@twoStores (d+4) 12 ((withRows B tab).machine.initial w).stack (fun _ : Bank 12 => [])) (u+v)
    (@twoStores (d+4) 12 Q (emptyStore 12)) at L
  rw [@twoStores_initial (d+4) 12 (withRows B tab) (@assembled d B n k tab bags bagTape) w] at L
  have fin := Block.seq_run L C
  have lim : u+v+t ≤ fieldsBound w.length T := by change _ ≤ q+(80*(w.length+q)+41); omega
  have ne0 : nextBanks (d+4) 12 8 ≠ 0 := (bank_groups_disjoint (0 : Bank (d+4)) (8 : Bank 12)).symm
  have ne1 : nextBanks (d+4) 12 8 ≠ 1 := (bank_groups_disjoint (1 : Bank (d+4)) (8 : Bank 12)).symm
  exact @serializeReversedLayoutBlock_runs (d+4+14) (@assembled d B n k tab bags bagTape) (nextBanks (d+4) 12 8)
    ne0 ne1 w x _ _ _ lim fin ((twoStores_right ..).trans rfl)

#print axioms decodeCanonicalLayout
#print axioms castAfter_runs
#print axioms toWord_runs
#print axioms timeBound_poly

end WidthPaper.ReductionComplete.Normalize.SignedBinary