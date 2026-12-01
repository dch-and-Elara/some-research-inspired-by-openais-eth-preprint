import RawHostBound
namespace WidthPaper.ReadTwo.Complete
set_option autoImplicit false

def cursorRank : NumCursor → Nat
  | .idle => 0
  | .anchor _ => 1
  | .tip _ _ _ => 2

def cursorKeys (keys : List Word) : NumCursor → Prop
  | .idle => True
  | .anchor a => a ∈ keys
  | .tip a v _ => a ∈ keys ∧ v ∈ keys ∧ a ≠ v

private theorem pluck_sublist {α : Type} {p : α → Bool} {xs : List α} {c : α} {rest : List α}
    (h : pluck p xs = some (c,rest)) : rest.Sublist xs := by
  induction xs generalizing rest with
  | nil => contradiction
  | cons a xs ih =>
    by_cases ha : p a = true
    · simp [pluck,ha] at h
      obtain ⟨rfl,rfl⟩ := h
      exact (List.Sublist.refl _).cons _
    · cases eq : pluck p xs with
      | none => simp [pluck,ha,eq] at h
      | some pair =>
        obtain ⟨v,ys⟩ := pair
        simp [pluck,ha,eq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact (ih eq).cons₂ _

private theorem freshMember {q : NumCursor} {c : NumClause} {u : Word} (h : findNew q c = some u) :
    u ∈ c.map Prod.snd ∧ q.loc u = none := by
  unfold findNew at h
  cases e : c.find? (fun l => (q.loc l.2).isNone) with
  | none => simp [e] at h
  | some l =>
    simp [e] at h
    subst u
    refine ⟨List.mem_map.mpr ⟨l,List.mem_of_find?_eq_some e,rfl⟩,?_⟩
    simpa using List.find?_some e

private theorem single {cs ds : List NumClause} {c : NumClause} {u : Word}
    (sub : cs.Sublist ds) (hc : c ∈ cs) (hu : u ∈ c.map Prod.snd) : u ∈ keysOf ds :=
  List.mem_flatMap.mpr ⟨c,sub.subset hc,hu⟩

/-- A numeric scheduler transition always reduces the clause/cursor
measure, retains source order, and keeps both search keys in the input. -/
theorem schedule_invariant {q q' : NumCursor} {cs ds rest : List NumClause} {es : List NumEvent}
    (sub : cs.Sublist ds) (keys : cursorKeys (keysOf ds) q)
    (step : scheduleStep q cs = some (es,q',rest)) :
    rest.Sublist ds ∧ cursorKeys (keysOf ds) q' ∧
    3*rest.length+cursorRank q' < 3*cs.length+cursorRank q := by
  have anchorCase (a : Word) (c : NumClause) (mem : c ∈ cs) (ha : a ∈ keysOf ds) :
      cursorKeys (keysOf ds) (anchorNumbered a c).2 := by
    cases h : findNew (.anchor a) c with
    | none => simpa [anchorNumbered,h,cursorKeys] using ha
    | some u =>
      obtain ⟨inC,free⟩ := freshMember h
      have ne : a ≠ u := by rintro rfl; simp [NumCursor.loc] at free
      simpa [anchorNumbered,h,cursorKeys] using And.intro ha (And.intro (single sub mem inC) ne)
  have ranks (c : NumCursor) : cursorRank c ≤ 2 := by cases c <;> simp [cursorRank]
  cases q with
  | idle =>
    cases cs with
    | nil => contradiction
    | cons c tail =>
      have small := (List.sublist_cons_self c tail).trans sub
      cases c with
      | nil =>
        cases step
        exact ⟨small,trivial,by simp [cursorRank]⟩
      | cons l ls =>
        let z := anchorNumbered l.2 (l::ls)
        have ha := single sub (by simp : l::ls ∈ (l::ls)::tail) (u := l.2) (by simp)
        have valid := anchorCase l.2 (l::ls) (by simp) ha
        change some (.introduce l.2 0::z.1,z.2,tail) = _ at step
        cases step
        exact ⟨small,valid,by have := ranks z.2; change 3*_+cursorRank z.2 < 3*(_+1)+0; omega⟩
  | anchor a =>
    cases hit : pluck (containsId a) cs with
    | none =>
      simp only [scheduleStep,hit,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨rfl,rfl,rfl⟩ := step
      exact ⟨sub,trivial,by simp [cursorRank]⟩
    | some pair =>
      obtain ⟨c,tail⟩ := pair
      have perm := (pluck_some hit).2
      have len := perm.length_eq
      have mem := perm.mem_iff.mpr (by simp : c ∈ c::tail)
      have val := anchorCase a c mem keys
      simp only [scheduleStep,hit,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨rfl,rfl,rfl⟩ := step
      refine ⟨(pluck_sublist hit).trans sub,val,?_⟩
      have := ranks (anchorNumbered a c).2
      simp only [cursorRank,List.length_cons] at *
      omega
  | tip a v b =>
    obtain ⟨ha,hv,ne⟩ := keys
    cases hit : pluck (containsId v) cs with
    | none =>
      simp only [scheduleStep,hit,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨rfl,rfl,rfl⟩ := step
      exact ⟨sub,ha,by simp [cursorRank]⟩
    | some pair =>
      obtain ⟨c,tail⟩ := pair
      have perm := (pluck_some hit).2
      have len := perm.length_eq
      have mem := perm.mem_iff.mpr (by simp : c ∈ c::tail)
      simp only [scheduleStep,hit,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨rfl,rfl,rfl⟩ := step
      refine ⟨(pluck_sublist hit).trans sub,?_,?_⟩
      · cases f : findNew (.tip a v b) c with
        | none => simpa [tipNumbered,f,cursorKeys] using ha
        | some u =>
          obtain ⟨inC,free⟩ := freshMember f
          have ne' : a ≠ u := by rintro rfl; simp [NumCursor.loc] at free
          simpa [tipNumbered,f,cursorKeys] using And.intro ha (And.intro (single sub mem inC) ne')
      · have := ranks (tipNumbered a v b c).2
        simp only [cursorRank,List.length_cons] at *
        omega

#print axioms schedule_invariant
end WidthPaper.ReadTwo.Complete
