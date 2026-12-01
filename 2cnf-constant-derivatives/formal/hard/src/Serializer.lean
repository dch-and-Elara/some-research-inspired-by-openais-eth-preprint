import Machine
import Mathlib.Tactic.FinCases

namespace WidthPaper.Emitter

inductive Field where
  | bit (b : Bool)
  | numeral (digits : Word)
  deriving DecidableEq

def Field.encode : Field → Word
  | .bit b => [b]
  | .numeral ds => List.replicate ds.length true ++ false :: ds

def digitWire : Word → Word
  | [] => []
  | b :: ds => true :: b :: digitWire ds

def Field.wire : Field → Word
  | .bit b => [false, b]
  | .numeral ds => true :: (digitWire ds.reverse ++ [false])

def fieldsWire (fields : List Field) : Word := fields.flatMap Field.wire
def fieldsEncode (fields : List Field) : Word := fields.flatMap Field.encode

private def registers {α : Type} (input output rev digits : α) : Fin 4 → α
  | ⟨0, _⟩ => input
  | ⟨1, _⟩ => output
  | ⟨2, _⟩ => rev
  | ⟨_, _⟩ => digits

private abbrev noOp := registers StackOp.keep .keep .keep .keep

/-- The serializer has a reverse-output stack and a numeral-digit stack.
The numeral wire sends digits least-significant first. -/
def serializer : Machine where
  work := 2
  states := 6
  start := 0
  action q top :=
    match q.val with
    | 0 =>
        match top 0 with
        | none => some (5, noOp)
        | some false => some (1, registers .pop .keep .keep .keep)
        | some true => some (2, registers .pop .keep .keep .keep)
    | 1 => (top 0).map fun b => (0, registers .pop .keep (.push b) .keep)
    | 2 =>
        match top 0 with
        | none => none
        | some false => some (4, registers .pop .keep (.push false) .keep)
        | some true => some (3, registers .pop .keep .keep .keep)
    | 3 => (top 0).map fun b => (2, registers .pop .keep (.push true) (.push b))
    | 4 =>
        match top 3 with
        | none => some (0, noOp)
        | some b => some (4, registers .keep .keep (.push b) .pop)
    | _ => (top 2).map fun b => (5, registers .keep (.push b) .pop .keep)

private def frame (q : Fin 6) (input output rev digits : Word) : Frame serializer :=
  ⟨q, registers input output rev digits⟩

private theorem step {q q' : Fin 6} {i o r d : Word}
    {a b c e : StackOp} {t : Nat} {result : Word}
    (h : serializer.action q (fun p => ((frame q i o r d).stack p).head?) =
      some (q', registers a b c e))
    (next : serializer.Runs (frame q' (a.apply i) (b.apply o) (c.apply r) (e.apply d)) t result) :
    serializer.Runs (frame q i o r d) (t+1) result := by
  apply Machine.Runs.next h
  have he : (fun p => (registers a b c e p).apply ((frame q i o r d).stack p)) =
      (frame q' (a.apply i) (b.apply o) (c.apply r) (e.apply d)).stack := by
    funext p
    fin_cases p <;> rfl
  have hf : (⟨q', (fun p => (registers a b c e p).apply ((frame q i o r d).stack p))⟩ :
      Frame serializer) = frame q' (a.apply i) (b.apply o) (c.apply r) (e.apply d) := by
    unfold frame at he ⊢
    exact congrArg (fun rs => (⟨q', rs⟩ : Frame serializer)) he
  rw [hf]
  exact next

private theorem flush (i o r d : Word) :
    serializer.Runs (frame 5 i o r d) (r.length+1) (r.reverse ++ o) := by
  induction r generalizing o with
  | nil => exact .halt rfl
  | cons z zs ih =>
      simpa [List.reverse_cons, List.append_assoc] using
        (step (q := 5) (i := i) (o := o) (r := z :: zs) (d := d)
          (a := .keep) (b := .push z) (c := .pop) (e := .keep) rfl (ih (z :: o)))

private theorem drain (ds i o r : Word) {t : Nat} {result : Word}
    (next : serializer.Runs (frame 0 i o (ds.reverse ++ r) []) t result) :
    serializer.Runs (frame 4 i o r ds) (t+1+ds.length) result := by
  induction ds generalizing r with
  | nil =>
      simpa using
        (step (q := 4) (i := i) (o := o) (r := r) (d := [])
          (a := .keep) (b := .keep) (c := .keep) (e := .keep) rfl next)
  | cons z zs ih =>
      have tail : serializer.Runs (frame 0 i o (zs.reverse ++ z :: r) []) t result := by
        simpa [List.reverse_cons, List.append_assoc] using next
      simpa [Nat.add_assoc] using
        (step (q := 4) (i := i) (o := o) (r := r) (d := z :: zs)
          (a := .keep) (b := .keep) (c := .push z) (e := .pop) rfl (ih (z :: r) tail))

private theorem scanDigits (ds i o r d : Word) {t : Nat} {result : Word}
    (next : serializer.Runs
      (frame 2 i o (List.replicate ds.length true ++ r) (ds.reverse ++ d)) t result) :
    serializer.Runs (frame 2 (digitWire ds ++ i) o r d) (t+2*ds.length) result := by
  induction ds generalizing r d with
  | nil => simpa [digitWire] using next
  | cons z zs ih =>
      have tail : serializer.Runs
          (frame 2 i o (List.replicate zs.length true ++ true :: r) (zs.reverse ++ z :: d))
          t result := by
        simpa only [List.length_cons, List.replicate_succ', List.reverse_cons, List.append_assoc,
          List.singleton_append] using next
      have first := ih (true :: r) (z :: d) tail
      have second := step (q := 3) (i := z :: (digitWire zs ++ i)) (o := o) (r := r) (d := d)
        (a := .pop) (b := .keep) (c := .push true) (e := .push z) rfl first
      have third := step (q := 2) (i := true :: z :: (digitWire zs ++ i)) (o := o) (r := r) (d := d)
        (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl second
      simpa [digitWire, Nat.mul_succ, Nat.add_assoc] using third

def Field.work : Field → Nat
  | .bit _ => 2
  | .numeral ds => 3*ds.length+3

private theorem doField (f : Field) (i o r : Word) {t : Nat} {result : Word}
    (next : serializer.Runs (frame 0 i o (f.encode.reverse ++ r) []) t result) :
    serializer.Runs (frame 0 (f.wire ++ i) o r []) (t+f.work) result := by
  cases f with
  | bit z =>
      have mid := step (q := 1) (i := z :: i) (o := o) (r := r) (d := [])
        (a := .pop) (b := .keep) (c := .push z) (e := .keep) rfl next
      have head := step (q := 0) (i := false :: z :: i) (o := o) (r := r) (d := [])
        (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl mid
      exact head
  | numeral ds =>
      have tail : serializer.Runs
          (frame 0 i o (ds.reverse ++ false :: (List.replicate ds.length true ++ r)) [])
          t result := by
        simpa [Field.encode, List.reverse_append, List.reverse_cons, List.append_assoc] using next
      have mid := drain ds i o (false :: (List.replicate ds.length true ++ r)) tail
      have sep := step (q := 2) (i := false :: i) (o := o)
        (r := List.replicate ds.length true ++ r) (d := ds)
        (a := .pop) (b := .keep) (c := .push false) (e := .keep) rfl mid
      have digits := scanDigits ds.reverse (false :: i) o r [] (by simpa using sep)
      have head := step (q := 0) (i := true :: (digitWire ds.reverse ++ false :: i))
        (o := o) (r := r) (d := []) (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl digits
      have arithmetic : t+1+ds.length+1+2*ds.length+1 = t+(Field.numeral ds).work := by
        simp only [Field.work]
        omega
      simpa [Field.wire, List.append_assoc, arithmetic] using head

def fieldWork (fs : List Field) : Nat := (fs.map Field.work).sum

private theorem runFields (fs : List Field) (o r : Word) :
    serializer.Runs (frame 0 (fieldsWire fs) o r [])
      (fieldWork fs + (fieldsEncode fs).length + r.length + 2)
      (r.reverse ++ fieldsEncode fs ++ o) := by
  induction fs generalizing r with
  | nil =>
      simpa [fieldsWire, fieldsEncode, fieldWork] using
        (step (q := 0) (i := []) (o := o) (r := r) (d := [])
          (a := .keep) (b := .keep) (c := .keep) (e := .keep) rfl (flush [] o r []))
  | cons f fs ih =>
      have h := doField f (fieldsWire fs) o r (ih (f.encode.reverse ++ r))
      simp only [fieldsWire, fieldsEncode, fieldWork, List.flatMap_cons, List.map_cons, List.sum_cons,
        List.reverse_append, List.reverse_reverse, List.length_append, List.length_reverse] at h ⊢
      have cost (a b c d e : Nat) : a+b+(c+d)+2+e = e+a+(c+b)+d+2 := by omega
      simpa [List.append_assoc, cost] using h

@[simp] theorem digitWire_length (ds : Word) : (digitWire ds).length = 2*ds.length := by
  induction ds with
  | nil => rfl
  | cons z zs ih => simp [digitWire, ih, Nat.mul_succ, Nat.add_assoc]

theorem field_bounds (f : Field) : f.encode.length ≤ f.wire.length ∧ f.work ≤ 2*f.wire.length := by
  cases f with
  | bit _ => simp [Field.encode, Field.wire, Field.work]
  | numeral _ =>
      simp [Field.encode, Field.wire, Field.work]
      omega

theorem fields_bounds (fs : List Field) :
    (fieldsEncode fs).length ≤ (fieldsWire fs).length ∧ fieldWork fs ≤ 2*(fieldsWire fs).length := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
      have hw := field_bounds f
      simp only [fieldsEncode, fieldsWire, fieldWork, List.flatMap_cons, List.length_append,
        List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Exact output on every well-formed stream, with linear primitive bit time. -/
theorem serializer_run (fs : List Field) :
    ∃ t ≤ 3*(fieldsWire fs).length+2,
      (Program.primitive serializer).Runs (fieldsWire fs) t (fieldsEncode fs) := by
  refine ⟨fieldWork fs + (fieldsEncode fs).length + 2, ?_, .primitive ?_⟩
  · have h := fields_bounds fs
    omega
  · have h : serializer.initial (fieldsWire fs) = frame 0 (fieldsWire fs) [] [] [] := by
      unfold Machine.initial frame
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [h]
    simpa using runFields fs [] []

end WidthPaper.Emitter
