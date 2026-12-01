import Serializer
import Instances
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log

namespace WidthPaper.Emitter

def natField (n : Nat) : Field := .numeral ((Nat.toDigits 2 n).map (· == '1'))

@[simp] theorem natField_encode (n : Nat) : (natField n).encode = natWord n := by
  simp only [natField, Field.encode, natWord, List.append_assoc, List.singleton_append]

def fieldList (f : α → List Field) (xs : List α) : List Field :=
  natField xs.length :: xs.flatMap f

def literalFields (l : Literal n) : List Field := [.bit l.sign, natField l.index.val]

def clauseFields (c : Literal n × Literal n) : List Field :=
  literalFields c.1 ++ literalFields c.2

def bagFields (b : List (Fin n)) : List Field := fieldList (fun v => [natField v.val]) b

def pathFields (x : PathInstance) : List Field :=
  [natField x.n, natField x.budget] ++ fieldList clauseFields x.clauses ++
    fieldList bagFields x.bags

@[simp] theorem fieldsEncode_nil : fieldsEncode [] = [] := rfl

@[simp] theorem fieldsEncode_cons (f : Field) (fs : List Field) :
    fieldsEncode (f :: fs) = f.encode ++ fieldsEncode fs := rfl

theorem fieldsEncode_append (fs gs : List Field) :
    fieldsEncode (fs ++ gs) = fieldsEncode fs ++ fieldsEncode gs := by
  simp [fieldsEncode, List.flatMap_append]

theorem fieldsEncode_flatMap (xs : List α) (f : α → List Field) :
    fieldsEncode (xs.flatMap f) = xs.flatMap (fun a => fieldsEncode (f a)) := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [List.flatMap_cons, fieldsEncode_append, ih]

@[simp] theorem fieldList_encode (f : α → List Field) (xs : List α) :
    fieldsEncode (fieldList f xs) = listWord (fun a => fieldsEncode (f a)) xs := by
  unfold fieldList listWord
  rw [fieldsEncode_cons, natField_encode, fieldsEncode_flatMap]

@[simp] theorem literalFields_encode (l : Literal n) :
    fieldsEncode (literalFields l) = literalWord l := by
  simp only [literalFields, fieldsEncode_cons, fieldsEncode_nil, natField_encode,
    List.append_nil, literalWord]
  rfl

@[simp] theorem clauseFields_encode (c : Literal n × Literal n) :
    fieldsEncode (clauseFields c) = literalWord c.1 ++ literalWord c.2 := by
  rw [clauseFields, fieldsEncode_append, literalFields_encode, literalFields_encode]

@[simp] theorem bagFields_encode (b : List (Fin n)) :
    fieldsEncode (bagFields b) = listWord (fun v => natWord v.val) b := by
  simp [bagFields]

@[simp] theorem pathFields_encode (x : PathInstance) : fieldsEncode (pathFields x) = x.word := by
  simp [pathFields, PathInstance.word, fieldsEncode_append, List.append_assoc]

def pathWire (x : PathInstance) : Word := fieldsWire (pathFields x)

theorem field_wire_le (f : Field) : f.wire.length ≤ 2*f.encode.length := by
  cases f with
  | bit _ => simp [Field.wire,Field.encode]
  | numeral _ =>
      simp [Field.wire,Field.encode]
      omega

theorem fields_wire_le (fs : List Field) : (fieldsWire fs).length ≤ 2*(fieldsEncode fs).length := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
      have hh := field_wire_le f
      simp only [fieldsWire, fieldsEncode, List.flatMap_cons, List.length_append] at ih ⊢
      omega

/-- The input to this continuation is the constituent field stream.
Every stack step pays for a bounded number of individual bit operations. -/
theorem path_serializer (x : PathInstance) :
    ∃ t ≤ 6*x.word.length+2, (Program.primitive serializer).Runs (pathWire x) t x.word := by
  obtain ⟨t,ht,h⟩ := serializer_run (pathFields x)
  have hs := fields_wire_le (pathFields x)
  rw [pathFields_encode] at h hs
  exact ⟨t, by omega, h⟩

theorem fieldsEncode_length_le (fs : List Field) (k : Nat)
    (h : ∀ f ∈ fs, f.encode.length ≤ k) : (fieldsEncode fs).length ≤ fs.length*k := by
  induction fs with
  | nil => simp [fieldsEncode]
  | cons f fs ih =>
      have hf := h f (List.mem_cons_self ..)
      have hrest := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
      simp only [fieldsEncode, List.flatMap_cons, List.length_append, List.length_cons,
        Nat.add_mul, Nat.one_mul] at hrest ⊢
      omega

theorem natWord_bound {n U : Nat} (h : n ≤ U) :
    (natWord n).length ≤ 2 * (Nat.log 2 U + 1) + 1 := by
  have hlt := h.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) U)
  have hdigits := Nat.toDigits_length 2 n (Nat.log 2 U + 1) (by omega) hlt
  simp only [natWord, List.length_append, List.length_replicate, List.length_map,
    List.length_cons, List.length_nil]
  omega

def pathMass (x : PathInstance) : Nat :=
  4 + 4*x.clauses.length + (x.bags.map (fun b => 1+b.length)).sum

theorem pathFields_count (x : PathInstance) : (pathFields x).length = pathMass x := by
  have hbags (bags : List (List (Fin x.n))) :
      (bags.flatMap bagFields).length = (bags.map fun b => 1+b.length).sum := by
    induction bags with
    | nil => rfl
    | cons b bs ih =>
      have hb (vs : List (Fin x.n)) : (vs.flatMap fun v => [natField v.val]).length = vs.length := by
        induction vs with
        | nil => rfl
        | cons v vs hv => simp [hv]
      simp [bagFields, fieldList, ih, hb, Nat.add_comm]
      omega
  have hclauses (cs : List (Literal x.n × Literal x.n)) :
      (cs.flatMap clauseFields).length = 4*cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp [clauseFields, literalFields, ih, Nat.add_comm]
      omega
  simp [pathFields, fieldList, pathMass, hbags, hclauses]
  omega

/-- Sizes of the actual lists and numeric IDs suffice for an encoded bit bound. -/
theorem path_word_length (x : PathInstance) (U : Nat)
    (hn : x.n ≤ U) (hk : x.budget ≤ U)
    (hc : x.clauses.length ≤ U) (hb : x.bags.length ≤ U)
    (hl : ∀ b ∈ x.bags, b.length ≤ U) :
    x.word.length ≤ pathMass x * (2 * (Nat.log 2 U + 1) + 1) := by
  rw [← pathFields_encode, ← pathFields_count]
  apply fieldsEncode_length_le
  intro f hf
  have hnat (n : Nat) (h : n ≤ U) :
      (natField n).encode.length ≤ 2*(Nat.log 2 U+1)+1 :=
    by simpa only [natField_encode] using natWord_bound h
  have hlit (l : Literal x.n) (g : Field) (hg : g ∈ literalFields l) :
      g.encode.length ≤ 2*(Nat.log 2 U+1)+1 := by
    simp only [literalFields, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl
    · simp [Field.encode]
    · exact hnat _ (l.index.isLt.le.trans hn)
  simp only [pathFields, fieldList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, List.mem_flatMap] at hf
  rcases hf with ((rfl | rfl) | (rfl | ⟨c, _, hcf⟩)) | (rfl | ⟨b,hb',hbf⟩)
  · exact hnat _ hn
  · exact hnat _ hk
  · exact hnat _ hc
  · rw [clauseFields, List.mem_append] at hcf
    exact hcf.elim (hlit c.1 f) (hlit c.2 f)
  · exact hnat _ hb
  · simp only [bagFields, fieldList, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at hbf
    rcases hbf with rfl | ⟨v,_,rfl⟩
    · exact hnat _ (hl b hb')
    · exact hnat _ (v.isLt.le.trans hn)

/-- Compose with a producer of fields on the *same* binary input. The producer
obligation explicitly includes time for computing those fields. -/
theorem run_encoded_pipeline {p : Program} {input : Word} {x : PathInstance} {t B : Nat}
    (producer : p.Runs input t (pathWire x)) (hB : t ≤ B) :
    ∃ s ≤ B + 1 + (6*x.word.length+2),
      (Program.then p (.primitive serializer)).Runs input s x.word := by
  obtain ⟨t', ht', h'⟩ := path_serializer x
  exact run_pipeline producer h' hB ht'

end WidthPaper.Emitter
