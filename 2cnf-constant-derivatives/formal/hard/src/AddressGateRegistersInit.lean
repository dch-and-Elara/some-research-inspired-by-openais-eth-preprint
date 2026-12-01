import DenseGateInitFromSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def seedRegisterInput (w : Word) (width : Nat) : Store 12 := fun j =>
  if j = 0 then w else if j = 3 then marks width else []

def seedExtra (zero : Bool) : Nat := if zero then 5 else 2

def seededRegisterStore (n width : Nat) (zero : Bool) : Store 12 := fun j =>
  if j = 1 then marks (2*n) else if j = 3 then marks width else if j = 4 then marks n
  else if j = 5 then marks (2*n+width+seedExtra zero)
  else if j = 8 then (seedWire zero).reverse else []

private def scanVariableCount : Block 12 := scan 0 (fun v => v == some true) (scatter [4,5,6])

private def addSeedSlots : Nat → Block 12
  | 0 => Block.skip
  | j+1 => (changeOne 5 (.push true)).seq (addSeedSlots j)

def prepareRegisterSeed (zero : Bool) : Block 12 :=
  scanVariableCount.seq ((changeOne 0 .pop).seq ((move 6 5).seq
    ((copyForward 5 1 7).seq ((copyForward 3 5 7).seq
      ((addSeedSlots (seedExtra zero)).seq (move 0 8))))))

private theorem addSeedSlots_runs (s : Store 12) (n : Nat) :
    (addSeedSlots n).Run s (2*n+1) (put s 5 (marks n++s 5)) := by
  induction n generalizing s with
  | zero => simpa only [addSeedSlots,Nat.mul_zero,Nat.zero_add,marks,List.replicate_zero,List.nil_append,
      put_same] using Block.skip_run s
  | succ n ih =>
    let m := put s 5 (true::s 5)
    have first := changeOne_run (5 : Bank 12) (.push true) s
    have rest := ih m
    have word : marks n++m 5 = marks (n+1)++s 5 := by
      rw [show m 5 = true::s 5 from put_here ..,show true::s 5 = marks 1++s 5 from rfl,
        ← List.append_assoc,marks_concat]
    rw [word,show put m 5 (marks (n+1)++s 5) = put s 5 (marks (n+1)++s 5) from put_again ..] at rest
    have rate : 2+(2*n+1) = 2*(n+1)+1 := by omega
    have full := Block.seq_run first rest
    rwa [rate] at full

theorem prepareRegisterSeed_runs (n width : Nat) (zero : Bool) :
    ∃ t ≤ 20*n+7*width+70,
      (prepareRegisterSeed zero).Run (seedRegisterInput (marks n++false::seedWire zero) width) t
        (seededRegisterStore n width zero) := by
  let w := seedWire zero
  let s := seedRegisterInput (marks n++false::w) width
  let a := put (put (put (seedRegisterInput (false::w) width) 4 (marks n)) 5 (marks n)) 6 (marks n)
  have grouped := scan_run (0 : Bank 12) (fun v => v == some true) (scatter [4,5,6]) s
    (marks n) (false::w) rfl
    (by intro b hb; simp [marks] at hb; simp [hb]) rfl
  have shape : scanned 0 (scatter [4,5,6]) s (marks n) (false::w) = a := by
    funext j
    fin_cases j <;> simp [scanned,scatter,s,a,seedRegisterInput,put,marks]
  rw [shape,marks_len] at grouped
  let b := put a 0 w
  have pop : (changeOne 0 .pop).Run a 2 b := changeOne_run 0 .pop a
  have double := move_run (k:=12) 6 5 (by decide) b
  rw [show b 6 = marks n from rfl,show b 5 = marks n from rfl,marks_len,marks_rev,marks_concat,
    show n+n = 2*n by omega] at double
  let c := put (put b 6 []) 5 (marks (2*n))
  have copy := copyForward_runs (5 : Bank 12) 1 7 (by decide) (by decide) (by decide) c rfl
  rw [show c 5 = marks (2*n) from put_here ..,show c 1 = [] from rfl,marks_len,List.append_nil] at copy
  let d := put c 1 (marks (2*n))
  have addWidth := copyForward_runs (3 : Bank 12) 5 7 (by decide) (by decide) (by decide) d rfl
  rw [show d 3 = marks width from rfl,show d 5 = marks (2*n) from rfl,marks_len,
    marks_concat,show width+2*n = 2*n+width from Nat.add_comm ..] at addWidth
  let e := put d 5 (marks (2*n+width))
  have addTag := addSeedSlots_runs e (seedExtra zero)
  rw [show e 5 = marks (2*n+width) from put_here ..,marks_concat,
    show seedExtra zero+(2*n+width) = 2*n+width+seedExtra zero from Nat.add_comm ..] at addTag
  let p := put e 5 (marks (2*n+width+seedExtra zero))
  have moveRecord := move_run (k:=12) 0 8 (by decide) p
  rw [show p 0 = w from rfl,show p 8 = [] from rfl,List.append_nil] at moveRecord
  have exactOut : put (put p 0 []) 8 w.reverse = seededRegisterStore n width zero := by
    funext j
    fin_cases j <;> rfl
  rw [exactOut] at moveRecord
  have exe := Block.seq_run grouped (Block.seq_run pop (Block.seq_run double
    (Block.seq_run copy (Block.seq_run addWidth (Block.seq_run addTag moveRecord)))))
  have G : seedExtra zero ≤ 5 := by cases zero <;> decide
  have W : w.length ≤ 12 := by cases zero <;> decide
  exact ⟨_,by omega,exe⟩

theorem seededFresh_exact (n width : Nat) (zero : Bool) :
    (seededRegisterStore n width zero 5).length =
      (2*n+width+(if zero then 1 else 0))+(seedBits zero).length := by
  cases zero <;> simp [seededRegisterStore,seedExtra,seedBits,marks_len,Nat.add_assoc]

#print axioms seededFresh_exact



#print axioms prepareRegisterSeed_runs

end WidthPaper.ReductionComplete.Normalize

