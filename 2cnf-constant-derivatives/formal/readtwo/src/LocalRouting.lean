import CursorEvents
namespace WidthPaper.ReadTwo.Complete
set_option autoImplicit false

def bornSide : NumCursor → Bool
  | .tip _ _ side => !side
  | _ => false

def clauseLoc (q : NumCursor) (c : NumClause) :=
  match findNew q c with
  | none => q.loc
  | some u => Function.update q.loc u (some (sideSlot (bornSide q)))

def localChunk (q : NumCursor) (c : NumClause) : List Event :=
  (match findNew q c with | none => [] | some _ => [.introduce (sideSlot (bornSide q))]) ++
  [.clause (clauseOnWords (clauseLoc q c) c)] ++
  (match q with | .tip _ _ side => [.forget (sideSlot side)] | _ => [])

def hostedNext (q : NumCursor) (c : NumClause) : NumCursor :=
  match q with
  | .idle => .idle
  | .anchor a | .tip a _ _ =>
    match findNew q c with
    | none => .anchor a
    | some u => .tip a u (bornSide q)

theorem anchor_chunk (a : Word) (c : NumClause) :
    emitSchedule (NumCursor.anchor a).loc (anchorNumbered a c).1 = localChunk (.anchor a) c ∧
    (anchorNumbered a c).2 = hostedNext (.anchor a) c := by
  cases e : findNew (.anchor a) c <;> simp [anchorNumbered,e,localChunk,clauseLoc,bornSide,hostedNext,
    emitSchedule,emitNumbered,updateNumbered]

theorem tip_chunk (a v : Word) (b : Bool) (c : NumClause) :
    emitSchedule (NumCursor.tip a v b).loc (tipNumbered a v b c).1 = localChunk (.tip a v b) c ∧
    (tipNumbered a v b c).2 = hostedNext (.tip a v b) c := by
  cases e : findNew (.tip a v b) c <;> simp [tipNumbered,e,localChunk,clauseLoc,bornSide,hostedNext,
    emitSchedule,emitNumbered,updateNumbered]

/-- With two slots per input clause, a host meeting one live identifier
has room for at most one fresh identifier, including repeated literals. -/
theorem hosted_fresh {q : NumCursor} {c : NumClause} (arity : c.length ≤ 2)
    (meets : c = [] ∨ ∃ l ∈ c, (q.loc l.2).isSome = true)
    (l : NumLiteral) (hl : l ∈ c) (absent : q.loc l.2 = none) : findNew q c = some l.2 := by
  obtain _ | ⟨a,_ | ⟨b,_ | ⟨u,us⟩⟩⟩ := c
  · contradiction
  · simp only [List.mem_singleton] at hl
    subst l
    simp [findNew,absent]
  · have one : (q.loc a.2).isSome = true ∨ (q.loc b.2).isSome = true := by
      simpa using meets
    simp at hl
    rcases hl with rfl|rfl
    · simp [findNew,absent]
    · have live : (q.loc a.2).isSome = true := one.resolve_right (by simp [absent])
      cases e : q.loc a.2 <;> simp [e] at live
      simp [findNew,e,absent]
  · simp at arity

theorem fresh_absent {q : NumCursor} {c : NumClause} {u : Word} (h : findNew q c = some u) :
    q.loc u = none ∧ u ∈ c.map Prod.snd := by
  cases e : c.find? (fun l => (q.loc l.2).isNone) with
  | none => simp [findNew,e] at h
  | some l =>
    simp [findNew,e] at h
    subst u
    exact ⟨by simpa using List.find?_some e,List.mem_map.mpr ⟨l,List.mem_of_find?_eq_some e,rfl⟩⟩

theorem assigned_known {q : NumCursor} {c : NumClause} {u : Word} {slot : Fin 3}
    (h : q.loc u = some slot) : clauseLoc q c u = some slot := by
  cases e : findNew q c with
  | none => simpa [clauseLoc,e] using h
  | some v =>
    have ne : u ≠ v := by intro eq; subst u; have := (fresh_absent e).1; simp_all
    simpa [clauseLoc,e,ne,Function.update_of_ne] using h

theorem assigned_new {q : NumCursor} {c : NumClause} (arity : c.length ≤ 2)
    (meets : c = [] ∨ ∃ l ∈ c, (q.loc l.2).isSome = true) {l : NumLiteral}
    (mem : l ∈ c) (h : q.loc l.2 = none) : clauseLoc q c l.2 = some (sideSlot (bornSide q)) := by
  have f := hosted_fresh arity meets l mem h
  simp [clauseLoc,f]

#print axioms hosted_fresh
#print axioms assigned_new
end WidthPaper.ReadTwo.Complete
