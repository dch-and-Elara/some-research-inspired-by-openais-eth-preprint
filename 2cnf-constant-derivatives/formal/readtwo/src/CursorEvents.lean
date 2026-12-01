import ScheduleCharge
namespace WidthPaper.ReadTwo.Complete
set_option autoImplicit false

def finalLoc (loc : Word → Option (Fin 3)) : List NumEvent → Word → Option (Fin 3)
  | [] => loc
  | e::es => finalLoc (updateNumbered loc e) es

theorem emit_chunks (loc : Word → Option (Fin 3)) (a b : List NumEvent) :
    emitSchedule loc (a++b) = emitSchedule loc a ++ emitSchedule (finalLoc loc a) b := by
  induction a generalizing loc with
  | nil => rfl
  | cons e es ih => simp [emitSchedule,finalLoc,ih]

private theorem freshLoc {q : NumCursor} {c : NumClause} {u : Word} (h : findNew q c = some u) :
    q.loc u = none := by
  unfold findNew at h
  cases e : c.find? (fun l => (q.loc l.2).isNone) with
  | none => simp [e] at h
  | some l => simp [e] at h; subst u; simpa using List.find?_some e

private theorem idleIntro (a : Word) :
    updateNumbered NumCursor.idle.loc (.introduce a 0) = (NumCursor.anchor a).loc := by
  funext i
  by_cases h : i = a <;> simp [NumCursor.loc,updateNumbered,Function.update_apply,h]

private theorem anchorFin (a : Word) (c : NumClause) :
    finalLoc (NumCursor.anchor a).loc (anchorNumbered a c).1 = (anchorNumbered a c).2.loc := by
  cases e : findNew (.anchor a) c with
  | none => simp [anchorNumbered,e,finalLoc,updateNumbered]
  | some u =>
    have free := freshLoc e
    have ne : u ≠ a := by intro h; rw [h] at free; simp [NumCursor.loc] at free
    funext i
    by_cases h : i = u <;> simp [anchorNumbered,e,finalLoc,updateNumbered,NumCursor.loc,
      h,ne]

private theorem tipFin (a v : Word) (side : Bool) (ne : a ≠ v) (c : NumClause) :
    finalLoc (NumCursor.tip a v side).loc (tipNumbered a v side c).1 = (tipNumbered a v side c).2.loc := by
  cases e : findNew (.tip a v side) c with
  | none =>
    funext i
    by_cases h : i = v <;> simp [tipNumbered,e,finalLoc,updateNumbered,NumCursor.loc,h,Ne.symm ne]
  | some u =>
    have free := freshLoc e
    have nua : u ≠ a := by intro h; rw [h] at free; simp [NumCursor.loc] at free
    have nuv : u ≠ v := by intro h; rw [h] at free; simp [NumCursor.loc,Ne.symm ne] at free
    funext i
    by_cases h : i = v
    · subst i; simp [tipNumbered,e,finalLoc,updateNumbered,NumCursor.loc,Ne.symm ne,Ne.symm nuv]
    by_cases hu : i = u <;> simp [tipNumbered,e,finalLoc,updateNumbered,NumCursor.loc,h,hu,nua,nuv]

theorem cursor_events_end {q q' : NumCursor} {cs rest : List NumClause} {es : List NumEvent}
    (distinct : ∀ a v b, q = .tip a v b → a ≠ v)
    (step : scheduleStep q cs = some (es,q',rest)) :
    finalLoc q.loc es = q'.loc := by
  cases q with
  | idle =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      cases c with
      | nil => cases step; rfl
      | cons l ls =>
        simp only [scheduleStep,Option.some.injEq,Prod.mk.injEq] at step
        obtain ⟨rfl,rfl,rfl⟩ := step
        simp only [finalLoc,idleIntro,anchorFin]
  | anchor a =>
    cases h : pluck (containsId a) cs with
    | none =>
      simp only [scheduleStep,h,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨rfl,rfl,rfl⟩ := step
      funext i
      by_cases e : i = a <;> simp [finalLoc,updateNumbered,NumCursor.loc,Function.update_apply,e]
    | some p =>
      obtain ⟨c,cs⟩ := p
      simp only [scheduleStep,h,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨rfl,rfl,rfl⟩ := step
      exact anchorFin _ _
  | tip a v b =>
    have ne := distinct a v b rfl
    cases h : pluck (containsId v) cs with
    | none =>
      simp only [scheduleStep,h,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨rfl,rfl,rfl⟩ := step
      funext i
      by_cases e : i = v <;> simp [finalLoc,updateNumbered,NumCursor.loc,Function.update_apply,e,Ne.symm ne]
    | some p =>
      obtain ⟨c,cs⟩ := p
      simp only [scheduleStep,h,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨rfl,rfl,rfl⟩ := step
      exact tipFin _ _ _ ne _

/-- Schedule each local chunk with exactly the cursor's slots. No array
of locations indexed by the declared binary domain is needed. -/
def cursorEvents : Nat → NumCursor → List NumClause → List Event
  | 0,_,_ => []
  | n+1,q,cs =>
    match scheduleStep q cs with
    | none => []
    | some (es,next,rest) => emitSchedule q.loc es ++ cursorEvents n next rest

theorem cursor_events_exact (n : Nat) (q : NumCursor) (cs ds : List NumClause)
    (sub : cs.Sublist ds) (live : cursorKeys (keysOf ds) q) :
    cursorEvents n q cs = emitSchedule q.loc (schedule n q cs) := by
  induction n generalizing q cs with
  | zero => rfl
  | succ n ih =>
    cases step : scheduleStep q cs with
    | none => simp [cursorEvents,schedule,step,emitSchedule]
    | some p =>
      obtain ⟨es,q',rest⟩ := p
      have ⟨sub',live',_⟩ := schedule_invariant sub live step
      have dist : ∀ a v b, q = .tip a v b → a ≠ v := by rintro a v b rfl; exact live.2.2
      simp only [cursorEvents,schedule,step,emit_chunks,cursor_events_end dist step,ih q' rest sub' live']

#print axioms cursor_events_exact
end WidthPaper.ReadTwo.Complete
