import NumScheduler

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false
set_option maxHeartbeats 4000000

open StackRawKeys (key)

def digitLoc (loc : Word → Option (Fin 3)) (r : Row) (v : Word) : Bool :=
  (loc v).elim false r

def clauseOnWords (loc : Word → Option (Fin 3)) (c : NumClause) : Table :=
  fun r => c.any fun l => digitLoc loc r l.2 == l.1

def updateNumbered (loc : Word → Option (Fin 3)) : NumEvent → Word → Option (Fin 3)
  | .introduce v j => Function.update loc v (some j)
  | .forget v _ => Function.update loc v none
  | .clause _ => loc

def emitNumbered (loc : Word → Option (Fin 3)) : NumEvent → Event
  | .introduce _ j => .introduce j
  | .forget _ j => .forget j
  | .clause c => .clause (clauseOnWords loc c)

private theorem updateNumbered_exact {n : Nat} (loc : Slots (Fin n)) (mirror : Word → Option (Fin 3))
    (h : ∀ i, mirror (key i) = loc i) (e : RawEvent n) (i : Fin n) :
    updateNumbered mirror (numberEvent e) (key i) = e.update loc i := by
  cases e with
  | clause c => exact h i
  | introduce v j =>
    by_cases e : i = v
    · subst i; simp [updateNumbered,numberEvent,RawEvent.update]
    · have en : key i ≠ key v := fun h' => e ((StackRawKeys.key_injective n) h')
      simp [updateNumbered,numberEvent,RawEvent.update,Function.update_of_ne,e,en,h]
  | forget v j =>
    by_cases e : i = v
    · subst i; simp [updateNumbered,numberEvent,RawEvent.update]
    · have en : key i ≠ key v := fun h' => e ((StackRawKeys.key_injective n) h')
      simp [updateNumbered,numberEvent,RawEvent.update,Function.update_of_ne,e,en,h]

private theorem emitNumbered_exact {n : Nat} (loc : Slots (Fin n)) (mirror : Word → Option (Fin 3))
    (h : ∀ i, mirror (key i) = loc i) (e : RawEvent n) :
    emitNumbered mirror (numberEvent e) = e.encode loc := by
  cases e with
  | introduce v j => rfl
  | forget v j => rfl
  | clause c =>
    apply congrArg Event.clause
    funext r
    simp only [clauseOnWords,clauseTable,clauseEval,List.any_map,Function.comp_def,
      recordOf,digitLoc,Literal.eval,h]
    apply List.any_congr rfl
    intro l
    cases e : loc l.index <;> simp [assign,e]

def emitSchedule (loc : Word → Option (Fin 3)) : List NumEvent → List Event
  | [] => []
  | e::es => emitNumbered loc e :: emitSchedule (updateNumbered loc e) es

theorem emitSchedule_exact {n : Nat} (loc : Slots (Fin n)) (mirror : Word → Option (Fin 3))
    (h : ∀ i, mirror (key i) = loc i) (es : List (RawEvent n)) :
    emitSchedule mirror (es.map numberEvent) = encodeEvents loc es := by
  induction es generalizing loc mirror with
  | nil => rfl
  | cons e es ih =>
    simp only [emitSchedule,encodeEvents,List.map_cons,emitNumbered_exact loc mirror h e]
    exact congrArg (List.cons _) (ih (e.update loc) (updateNumbered mirror (numberEvent e))
      (updateNumbered_exact loc mirror h e))

/-- Reference schedule on the parser's numeric records, composed with
exact finite-slot truth tables. -/
def compileNumeric (cs : List NumClause) : List Event :=
  emitSchedule (fun _ => none) (schedule (3*cs.length+1) .idle cs)

theorem compileNumeric_exact (x : Raw2CNF) :
    compileNumeric (x.clauses.map (List.map recordOf)) = compiledEvents x := by
  unfold compileNumeric compiledEvents rawEvents
  rw [List.length_map]
  have h := schedule_exact (3*x.clauses.length+1) (.idle : Cursor x.n) x.clauses
  rw [show schedule (3*x.clauses.length+1) .idle (x.clauses.map (List.map recordOf)) =
      (sweep (3*x.clauses.length+1) .idle x.clauses).map numberEvent from h]
  exact emitSchedule_exact (Context.empty x.n).loc (fun _ => none) (fun _ => rfl) _

#print axioms compileNumeric_exact
end WidthPaper.ReadTwo.Complete
