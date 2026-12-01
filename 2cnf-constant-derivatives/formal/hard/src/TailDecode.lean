import TailFields
import MachineEndpoint
import RawPositive

namespace WidthPaper.FinalTail

open Emitter

private theorem mapM_of_bounds {A B : Type} (f : A → Option B) (back : B → A)
    (xs : List A) (h : ∀ a ∈ xs, ∃ b, f a = some b ∧ back b = a) :
    ∃ ys, xs.mapM f = some ys ∧ ys.map back = xs := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨b,hb,hval⟩ := h a (List.mem_cons_self ..)
    obtain ⟨ys,hy,hey⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b::ys,by simp [List.mapM_cons,hb,hy],by simp [hval,hey]⟩

private theorem mapM_preserves {A B : Type} (f : A → Option B) (back : B → A)
    (h : ∀ a b, f a = some b → back b = a) {xs : List A} {ys : List B}
    (he : xs.mapM f = some ys) : ys.map back = xs := by
  induction xs generalizing ys with
  | nil => obtain rfl : [] = ys := Option.some.inj he; rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at he
    cases hf : f a with
    | none => simp [hf] at he
    | some b =>
      cases hr : xs.mapM f with
      | none => simp [hf,hr] at he
      | some zs =>
        have eq : b::zs = ys := by simpa [hf,hr] using he
        rw [← eq,List.map_cons,h a b hf,ih hr]

def rawPair {n : Nat} (e : Literal n × Literal n) : RawEdge :=
  (rawLiteral e.1,rawLiteral e.2)

def bounded (g : RawLayout) : Prop :=
  (∀ e ∈ g.edges.toList, e.1.1 < g.n ∧ e.2.1 < g.n) ∧
  (∀ b ∈ g.bags.toList, ∀ v ∈ b, v < g.n)

def decodeID (n a : Nat) : Option (Fin n) :=
  if h : a < n then some ⟨a,h⟩ else none

open private WidthPaper.Emitter.finiteLiteral from FunctionalEmitter in
def decodeEdge (n : Nat) (e : RawEdge) : Option (Literal n × Literal n) := do
  return (← WidthPaper.Emitter.finiteLiteral n e.1, ← WidthPaper.Emitter.finiteLiteral n e.2)

open private WidthPaper.Emitter.finiteLiteral from FunctionalEmitter in
theorem decodeEdge_of_lt (n : Nat) (e : RawEdge) (h : e.1.1 < n ∧ e.2.1 < n) :
    ∃ b, decodeEdge n e = some b ∧ rawPair b = e := by
  refine ⟨(⟨⟨e.1.1,h.1⟩,e.1.2⟩,⟨⟨e.2.1,h.2⟩,e.2.2⟩),?_,rfl⟩
  simp [decodeEdge,WidthPaper.Emitter.finiteLiteral,h.1,h.2]

open private WidthPaper.Emitter.finiteLiteral from FunctionalEmitter in
theorem decodeEdge_back (n : Nat) (e : RawEdge) (b : Literal n × Literal n)
    (h : decodeEdge n e = some b) : rawPair b = e := by
  by_cases h₁ : e.1.1 < n <;> by_cases h₂ : e.2.1 < n <;>
    simp [decodeEdge,WidthPaper.Emitter.finiteLiteral,h₁,h₂] at h
  rw [← h]
  rfl

private theorem decodeID_back (n a : Nat) (b : Fin n) (h : decodeID n a = some b) :
    b.val = a := by
  unfold decodeID at h
  split at h
  · exact congrArg Fin.val (Option.some.inj h).symm
  · contradiction

theorem layout_fields_of_decode {g : RawLayout} {x : PathInstance} (h : g.toInstance = some x) :
    ∃ _ : x.n = g.n, x.budget = g.k ∧ x.clauses.map rawPair = g.edges.toList ∧
      x.bags.map (List.map Fin.val) = g.bags.toList := by
  change (do
    let es ← g.edges.toList.mapM (decodeEdge g.n)
    let bs ← g.bags.toList.mapM (List.mapM (decodeID g.n))
    pure (⟨g.n,es,g.k,bs⟩ : PathInstance)) = some x at h
  cases he : g.edges.toList.mapM (decodeEdge g.n) with
  | none => simp [he] at h
  | some es =>
    cases hb : g.bags.toList.mapM (List.mapM (decodeID g.n)) with
    | none => simp [he,hb] at h
    | some bs =>
      rw [he,hb] at h
      have hx : (⟨g.n,es,g.k,bs⟩ : PathInstance) = x := Option.some.inj h
      subst x
      exact ⟨rfl,rfl,mapM_preserves _ _ (decodeEdge_back g.n) he,
        mapM_preserves _ _ (fun _ _ => mapM_preserves _ _ (decodeID_back g.n)) hb⟩

theorem bounded_decode (g : RawLayout) (h : bounded g) : ∃ x, g.toInstance = some x := by
  obtain ⟨es,he,_⟩ := mapM_of_bounds (decodeEdge g.n) rawPair g.edges.toList
    (fun e hm => decodeEdge_of_lt _ _ (h.1 e hm))
  obtain ⟨bs,hb,_⟩ := mapM_of_bounds (List.mapM (decodeID g.n)) (List.map Fin.val)
    g.bags.toList (fun b hm => mapM_of_bounds _ _ b (fun v hv =>
      ⟨⟨v,h.2 b hm v hv⟩,by simp [decodeID,h.2 b hm v hv],rfl⟩))
  refine ⟨⟨g.n,es,g.k,bs⟩,?_⟩
  change (do
    let a ← g.edges.toList.mapM (decodeEdge g.n)
    let b ← g.bags.toList.mapM (List.mapM (decodeID g.n))
    pure (⟨g.n,a,g.k,b⟩ : PathInstance)) = _
  simp [he,hb]

def rawLiteralFields (l : RawLiteral) : List Field := [.bit l.2,natField l.1]
def rawEdgeFields (e : RawEdge) : List Field := rawLiteralFields e.1 ++ rawLiteralFields e.2
def rawBagFields (b : List Nat) : List Field := fieldList (fun v => [natField v]) b

def rawFields (g : RawLayout) : List Field :=
  [natField g.n,natField g.k] ++ fieldList rawEdgeFields g.edges.toList ++
    fieldList rawBagFields g.bags.toList

theorem decoded_fields {g : RawLayout} {x : PathInstance} (h : g.toInstance = some x) :
    pathFields x = rawFields g := by
  obtain ⟨hn,hk,he,hb⟩ := layout_fields_of_decode h
  unfold pathFields rawFields
  rw [← he,← hb,← hn,← hk]
  have hed (e : Literal x.n × Literal x.n) : rawEdgeFields (rawPair e) = clauseFields e := rfl
  have hbd (b : List (Fin x.n)) : rawBagFields (b.map Fin.val) = bagFields b := by
    simp [rawBagFields,bagFields,fieldList,List.flatMap_map]
  simp only [fieldList,List.length_map,List.flatMap_map,hed,hbd]

theorem decoded_word {g : RawLayout} {x : PathInstance} (h : g.toInstance = some x) :
    x.word = fieldsEncode (rawFields g) ∧ pathWire x = fieldsWire (rawFields g) := by
  rw [← decoded_fields h,pathFields_encode]
  exact ⟨rfl,rfl⟩

#print axioms bounded_decode
#print axioms decoded_word

end WidthPaper.FinalTail
