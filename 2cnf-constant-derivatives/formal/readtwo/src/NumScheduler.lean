import NumberedSweep

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false
set_option maxHeartbeats 3500000

open StackRawKeys (key)

inductive NumEvent
  | introduce (v : Word) (j : Fin 3)
  | clause (c : NumClause)
  | forget (v : Word) (j : Fin 3)

def numberEvent {n : Nat} : RawEvent n → NumEvent
  | .introduce v j => .introduce (key v) j
  | .forget v j => .forget (key v) j
  | .clause c => .clause (c.map recordOf)

def anchorNumbered (a : Word) (c : NumClause) : List NumEvent × NumCursor :=
  match findNew (.anchor a) c with
  | none => ([.clause c],.anchor a)
  | some u => ([.introduce u (sideSlot false),.clause c],.tip a u false)

def tipNumbered (a v : Word) (side : Bool) (c : NumClause) : List NumEvent × NumCursor :=
  match findNew (.tip a v side) c with
  | none => ([.clause c,.forget v (sideSlot side)],.anchor a)
  | some u => ([.introduce u (sideSlot (!side)),.clause c,.forget v (sideSlot side)],.tip a u (!side))

private theorem anchorNumbered_exact {n : Nat} (a : Fin n) (c : Clause n) :
    anchorNumbered (key a) (c.map recordOf) =
      ((anchorClause a c).1.map numberEvent, numberedCursor (anchorClause a c).2) := by
  have e := findNew_numbered (Cursor.anchor a) c
  change findNew (.anchor (key a)) (c.map recordOf) = (newVariable (.anchor a) c).map key at e
  unfold anchorNumbered anchorClause
  rw [e]
  cases newVariable (.anchor a) c <;> rfl

private theorem tipNumbered_exact {n : Nat} (a v : Fin n) (side : Bool) (c : Clause n) :
    tipNumbered (key a) (key v) side (c.map recordOf) =
      ((tipClause a v side c).1.map numberEvent, numberedCursor (tipClause a v side c).2) := by
  have e := findNew_numbered (Cursor.tip a v side) c
  change findNew (.tip (key a) (key v) side) (c.map recordOf) = (newVariable (.tip a v side) c).map key at e
  unfold tipNumbered tipClause
  rw [e]
  cases newVariable (.tip a v side) c <;> rfl

def scheduleStep (q : NumCursor) (pending : List NumClause) :
    Option (List NumEvent × NumCursor × List NumClause) :=
  match q,pending with
  | .idle, [] => none
  | .idle, []::cs => some ([.clause []],.idle,cs)
  | .idle, (l::ls)::cs =>
    let (es,next) := anchorNumbered l.2 (l::ls)
    some (.introduce l.2 0::es,next,cs)
  | .anchor a, cs =>
    match pluck (containsId a) cs with
    | none => some ([.forget a 0],.idle,cs)
    | some (c,rest) =>
      let (es,next) := anchorNumbered a c
      some (es,next,rest)
  | .tip a v side, cs =>
    match pluck (containsId v) cs with
    | none => some ([.forget v (sideSlot side)],.anchor a,cs)
    | some (c,rest) =>
      let (es,next) := tipNumbered a v side c
      some (es,next,rest)

def mapStep {n : Nat} (p : List (RawEvent n) × Cursor n × List (Clause n)) :
    List NumEvent × NumCursor × List NumClause :=
  (p.1.map numberEvent,numberedCursor p.2.1,p.2.2.map (List.map recordOf))

theorem scheduleStep_exact {n : Nat} (q : Cursor n) (cs : List (Clause n)) :
    scheduleStep (numberedCursor q) (cs.map (List.map recordOf)) = (sweepStep q cs).map mapStep := by
  cases q with
  | idle =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      cases c with
      | nil => rfl
      | cons l ls =>
        simp only [numberedCursor,List.map_cons,scheduleStep,recordOf,sweepStep]
        have e := anchorNumbered_exact l.index (l::ls)
        simp only [List.map_cons,recordOf] at e
        rw [e]
        cases anchorClause l.index (l::ls); rfl
  | anchor a =>
    simp only [numberedCursor,scheduleStep,pluck_numbered,sweepStep]
    cases e : pluck (containsVar a) cs with
    | none => rfl
    | some p =>
      obtain ⟨c,rest⟩ := p
      simp only [Option.map_some,anchorNumbered_exact]
      cases anchorClause a c; rfl
  | tip a v side =>
    simp only [numberedCursor,scheduleStep,pluck_numbered,sweepStep]
    cases e : pluck (containsVar v) cs with
    | none => rfl
    | some p =>
      obtain ⟨c,rest⟩ := p
      simp only [Option.map_some,tipNumbered_exact]
      cases tipClause a v side c; rfl

def schedule : Nat → NumCursor → List NumClause → List NumEvent
  | 0, _, _ => []
  | fuel+1, q, cs =>
    match scheduleStep q cs with
    | none => []
    | some (es,q',rest) => es ++ schedule fuel q' rest

theorem schedule_exact {n : Nat} (fuel : Nat) (q : Cursor n) (cs : List (Clause n)) :
    schedule fuel (numberedCursor q) (cs.map (List.map recordOf)) =
      (sweep fuel q cs).map numberEvent := by
  induction fuel generalizing q cs with
  | zero => rfl
  | succ fuel ih =>
    simp only [schedule,sweep,scheduleStep_exact]
    cases e : sweepStep q cs with
    | none => rfl
    | some p =>
      obtain ⟨es,q',rest⟩ := p
      simp only [Option.map_some,mapStep,List.map_append]
      rw [ih]

#print axioms scheduleStep_exact
#print axioms schedule_exact

end WidthPaper.ReadTwo.Complete
