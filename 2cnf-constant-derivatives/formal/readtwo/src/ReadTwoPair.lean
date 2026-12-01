import ReadTwoCounter

namespace WidthPaper.ReadTwo.Counter.Pair

open AOracleMachineTime

/-- Prepares the two equal-width counter fields for the comparator. Each
working stack has one fixed job, respectively the length prefix, left and
right operand. -/
private def reg (xs out ticks a b : Word) (i : Fin 5) : Word :=
  match i.val with | 0 => xs | 1 => out | 2 => ticks | 3 => a | _ => b

private def ops (i0 i1 i2 i3 i4 : StackOp) (i : Fin 5) : StackOp :=
  match i.val with | 0 => i0 | 1 => i1 | 2 => i2 | 3 => i3 | _ => i4

private theorem apply_ops (i0 i1 i2 i3 i4 : StackOp) (xs out ticks a b : Word) :
    (fun i => (ops i0 i1 i2 i3 i4 i).apply (reg xs out ticks a b i)) =
      reg (i0.apply xs) (i1.apply out) (i2.apply ticks) (i3.apply a) (i4.apply b) := by
  funext i
  fin_cases i <;> rfl

private def pending (b : Bool) : Fin 6 := if b then 5 else 4
def pack : Machine where
  work := 3
  states := 6
  start := 0
  action q top :=
    match q.val with
    | 0 => match top 0 with
      | some true => some (0, ops .pop .keep (.push true) .keep .keep)
      | some false => some (1, ops .pop .keep .keep .keep .keep)
      | none => none
    | 1 => match top 2 with
      | none => some (2, ops .keep .keep .keep .keep .keep)
      | some _ => (top 0).map fun b => (1, ops .pop .keep .pop (.push b) .keep)
    | 2 => match top 0 with
      | none => some (3, ops .keep .keep .keep .keep .keep)
      | some b => some (2, ops .pop .keep .keep .keep (.push b))
    | 3 => do
      let a ← top 3
      let b ← top 4
      return (pending a,ops .keep (.push b) .keep .pop .pop)
    | _ => some (3,ops .keep (.push (q.val == 5)) .keep .keep .keep)

private theorem emit (xs : List (Bool × Bool)) (out : Word) :
    pack.Runs ⟨(3 : Fin 6),reg [] out [] (xs.map Prod.fst) (xs.map Prod.snd)⟩
      (2*xs.length+1) (records xs.reverse ++ out) := by
  induction xs generalizing out with
  | nil => exact Machine.Runs.halt (by rfl)
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    rw [List.length_cons,show 2*(xs.length+1)+1=(2*xs.length+1)+1+1 by omega]
    apply Machine.Runs.next (q := pending a) (op := ops .keep (.push b) .keep .pop .pop)
    · rfl
    · erw [apply_ops]
      apply Machine.Runs.next (q := (3 : Fin 6)) (op := ops .keep (.push a) .keep .keep .keep)
      · cases a <;> rfl
      · erw [apply_ops]
        simpa [records,List.reverse_cons,List.flatMap_append,List.append_assoc,StackOp.apply]
          using ih (a::b::out)

private theorem load_right (xs a acc : Word) (t : Nat) (out : Word)
    (later : pack.Runs ⟨(3 : Fin 6),reg [] [] [] a (xs.reverse ++ acc)⟩ t out) :
    pack.Runs ⟨(2 : Fin 6),reg xs [] [] a acc⟩ (t+xs.length+1) out := by
  induction xs generalizing acc with
  | nil =>
    apply Machine.Runs.next (q := (3 : Fin 6)) (op := ops .keep .keep .keep .keep .keep)
    · rfl
    · erw [apply_ops]
      simpa [StackOp.apply] using later
  | cons b xs ih =>
    rw [List.length_cons, show t+(xs.length+1)+1=(t+xs.length+1)+1 by omega]
    apply Machine.Runs.next (q := (2 : Fin 6)) (op := ops .pop .keep .keep .keep (.push b))
    · rfl
    · erw [apply_ops]
      apply ih (b::acc)
      simpa [List.reverse_cons,List.append_assoc] using later

private theorem load_left (xs b acc : Word) (t : Nat) (out : Word)
    (later : pack.Runs ⟨(2 : Fin 6),reg b [] [] (xs.reverse ++ acc) []⟩ t out) :
    pack.Runs ⟨(1 : Fin 6),reg (xs++b) [] (List.replicate xs.length true) acc []⟩
      (t+xs.length+1) out := by
  induction xs generalizing acc with
  | nil =>
    apply Machine.Runs.next (q := (2 : Fin 6)) (op := ops .keep .keep .keep .keep .keep)
    · rfl
    · erw [apply_ops]
      simpa [StackOp.apply] using later
  | cons h xs ih =>
    rw [List.length_cons, List.replicate_succ,
      show t+(xs.length+1)+1=(t+xs.length+1)+1 by omega]
    apply Machine.Runs.next (q := (1 : Fin 6)) (op := ops .pop .keep .pop (.push h) .keep)
    · rfl
    · erw [apply_ops]
      apply ih (h::acc)
      simpa [List.reverse_cons,List.append_assoc] using later

private theorem load_header (n seen t : Nat) (xs out : Word)
    (later : pack.Runs ⟨(1 : Fin 6),reg xs [] (List.replicate (n+seen) true) [] []⟩ t out) :
    pack.Runs ⟨(0 : Fin 6),reg (List.replicate n true ++ false::xs) []
      (List.replicate seen true) [] []⟩ (t+n+1) out := by
  induction n generalizing seen with
  | zero =>
    apply Machine.Runs.next (q := (1 : Fin 6)) (op := ops .pop .keep .keep .keep .keep)
    · rfl
    · erw [apply_ops]
      simpa [StackOp.apply] using later
  | succ n ih =>
    rw [List.replicate_succ,show t+(n+1)+1=(t+n+1)+1 by omega]
    apply Machine.Runs.next (q := (0 : Fin 6)) (op := ops .pop .keep (.push true) .keep .keep)
    · rfl
    · erw [apply_ops]
      change pack.Runs ⟨_,reg (List.replicate n true ++ false::xs) []
        (true::List.replicate seen true) [] []⟩ _ _
      rw [← List.replicate_succ]
      apply ih (seen+1)
      simpa only [Nat.succ_add,Nat.add_succ] using later

theorem pack_run (a b : Word) (h : a.length = b.length) :
    (Program.primitive pack).Runs (pairWord a b) (5*a.length+4) (records (a.zip b)) := by
  have done_ := emit (a.zip b).reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse,
    List.length_zip, ← h, min_self, List.map_reverse, List.map_reverse,
    zip_map_fst a b h, zip_map_snd a b h] at done_
  have right := load_right b a.reverse [] _ _ (by simpa using done_)
  have left := load_left a b [] _ _ (by simpa using right)
  have head_ := load_header a.length 0 _ (a++b) _ (by simpa using left)
  apply Program.Runs.primitive
  have start (word : Word) : pack.initial word =
      ⟨(0 : Fin 6),reg word [] [] [] []⟩ := by
    unfold Machine.initial
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [start]
  simp only [pairWord, List.append_assoc,List.cons_append]
  convert head_ using 1
  omega

theorem compare_pairWord (a b : Word) (h : a.length = b.length) :
    (Program.then (.primitive pack) (.primitive Counter.machine)).Runs (pairWord a b)
      (7*a.length+7) [decide (bitsValue a < bitsValue b)] := by
  convert Program.Runs.then (pack_run a b h) (compare_run a b h) using 1
  omega

#print axioms pack_run
#print axioms compare_pairWord
end WidthPaper.ReadTwo.Counter.Pair
