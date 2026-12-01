import GateWalkStream
namespace WidthPaper.FinalHard.RawTableau.InputFraming
open WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.FinalHard.RawTableau.CompactGate
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Base frame: unread raw bytes, remaining source length, reversed immutable
source payload, and recovered total tableau width. -/
def st (raw rem buf : Word) (w : Nat) : Store 12 :=
  ![raw,[],rem,buf,[],marks w,[],[],[],[],[],[],[],[]]

def witnessStep : Block 12 := atom fun _ j =>
  if j=0 then .pop else if j=5 then .push true else .keep

def knownLenStep : Block 12 := atom fun _ j =>
  if j=0 then .pop else if j=2 ∨ j=3 ∨ j=5 then .push true else .keep

def knownDelim : Block 12 := atom fun _ j =>
  if j=0 then .pop else if j=3 then .push false else if j=5 then .push true else .keep

def payloadStep : Block 12 := atom fun tops_ j =>
  if j=0 ∨ j=2 then .pop else if j=3 then .push ((tops_ 0).getD false)
  else if j=5 then .push true else .keep

def readWitness := seq (loop (marked (0:Bank 12)) witnessStep) (changeOne 0 .pop)
def readKnownLength := seq (loop (marked (0:Bank 12)) knownLenStep) knownDelim
def readPayload := loop (nonempty (2:Bank 12)) payloadStep

private theorem witnessStep_run (raw rem buf : Word) (w : Nat) :
    witnessStep.Run (st (true::raw) rem buf w) 2 (st raw rem buf (w+1)) := by
  let s := st (true::raw) rem buf w
  let op := fun (_ : Tops 12) (j : Bank 12) => if j=0 then StackOp.pop else if j=5 then .push true else .keep
  have e : update (op (tops s)) s=st raw rem buf (w+1) := by funext i;fin_cases i <;> rfl
  exact e ▸ atom_run op s

private theorem lenStep_run (raw rem buf : Word) (w : Nat) :
    knownLenStep.Run (st (true::raw) rem buf w) 2 (st raw (true::rem) (true::buf) (w+1)) := by
  let s := st (true::raw) rem buf w
  let op := fun (_ : Tops 12) (j : Bank 12) =>
    if j=0 then StackOp.pop else if j=2 ∨ j=3 ∨ j=5 then .push true else .keep
  have e : update (op (tops s)) s=st raw (true::rem) (true::buf) (w+1) := by funext i;fin_cases i <;> rfl
  exact e ▸ atom_run op s

private theorem delim_run (raw rem buf : Word) (w : Nat) :
    knownDelim.Run (st (false::raw) rem buf w) 2 (st raw rem (false::buf) (w+1)) := by
  let s := st (false::raw) rem buf w
  let op := fun (_ : Tops 12) (j : Bank 12) =>
    if j=0 then StackOp.pop else if j=3 then .push false else if j=5 then .push true else .keep
  have e : update (op (tops s)) s=st raw rem (false::buf) (w+1) := by funext i;fin_cases i <;> rfl
  exact e ▸ atom_run op s

private theorem payloadStep_run (b : Bool) (raw rem buf : Word) (w : Nat) :
    payloadStep.Run (st (b::raw) (true::rem) buf w) 2 (st raw rem (b::buf) (w+1)) := by
  let s := st (b::raw) (true::rem) buf w
  let op := fun (v : Tops 12) (j : Bank 12) =>
    if j=0 ∨ j=2 then StackOp.pop else if j=3 then .push ((v 0).getD false)
    else if j=5 then .push true else .keep
  have e : update (op (tops s)) s=st raw rem (b::buf) (w+1) := by funext i;fin_cases i <;> rfl
  exact e ▸ atom_run op s

private theorem witnessLoop (a : Nat) (raw rem buf : Word) (w : Nat) :
    (loop (marked (0:Bank 12)) witnessStep).Run (st (marks a++false::raw) rem buf w) (3*a+1)
      (st (false::raw) rem buf (w+a)) := by
  induction a generalizing w with
  | zero => exact loop_done rfl
  | succ n ih =>
    have A := witnessStep_run (marks n++false::raw) rem buf w
    have B := ih (w+1)
    rw [show w+1+n=w+(n+1) by omega] at B
    have R := loop_step (by rfl : marked 0 (tops (st (true::(marks n++false::raw)) rem buf w))=true) A B
    exact (show 2+(3*n+1)+1=3*(n+1)+1 by omega) ▸ R

private theorem witness (a : Nat) (raw rem buf : Word) (w : Nat) :
    readWitness.Run (st (marks a++false::raw) rem buf w) (3*a+3) (st raw rem buf (w+a)) := by
  have A := witnessLoop a raw rem buf w
  have B := changeOne_run 0 .pop (st (false::raw) rem buf (w+a))
  have e : put (st (false::raw) rem buf (w+a)) 0 raw=st raw rem buf (w+a) := by funext i;fin_cases i <;> rfl
  change (changeOne 0 .pop).Run _ 2 (put (st (false::raw) rem buf (w+a)) 0 raw) at B
  rw [e] at B;exact (show 3*a+1+2=3*a+3 by omega) ▸ seq_run A B

private theorem knownLoop (n : Nat) (raw : Word) (k w : Nat) :
    (loop (marked (0:Bank 12)) knownLenStep).Run (st (marks n++false::raw) (marks k) (marks k) w)
      (3*n+1) (st (false::raw) (marks (k+n)) (marks (k+n)) (w+n)) := by
  induction n generalizing k w with
  | zero => exact loop_done rfl
  | succ n ih =>
    have A := lenStep_run (marks n++false::raw) (marks k) (marks k) w
    have B := ih (k+1) (w+1)
    rw [show k+1+n=k+(n+1) by omega,show w+1+n=w+(n+1) by omega] at B
    have R := loop_step (by rfl : marked 0 (tops (st (true::(marks n++false::raw))
      (marks k) (marks k) w))=true) A B
    exact (show 2+(3*n+1)+1=3*(n+1)+1 by omega) ▸ R

private theorem payload (x tail buf : Word) (w : Nat) :
    readPayload.Run (st (x++tail) (marks x.length) buf w) (3*x.length+1)
      (st tail [] (x.reverse++buf) (w+x.length)) := by
  induction x generalizing w buf with
  | nil => simpa only [List.nil_append,List.reverse_nil,List.length_nil,Nat.add_zero,Nat.mul_zero,Nat.zero_add]
      using (show readPayload.Run (st tail [] buf w) 1 (st tail [] buf w) from loop_done rfl)
  | cons bit xs ih =>
    have A := payloadStep_run bit (xs++tail) (marks xs.length) buf w
    have B := ih (bit::buf) (w+1)
    rw [show w+1+xs.length=w+(bit::xs).length by simp;omega] at B
    have R := loop_step (by rfl : nonempty 2 (tops (st (bit::(xs++tail)) (true::marks xs.length) buf w))=true) A B
    have e : xs.reverse++(bit::buf)=(bit::xs).reverse++buf := by simp [List.reverse_cons,List.append_assoc]
    rw [e] at R
    exact (show 2+(3*xs.length+1)+1=3*(bit::xs).length+1 by simp;omega) ▸ R

def split : Block 12 := seq readWitness (seq readKnownLength (seq readPayload (move 3 12)))

def framingCost (a n : Nat) := 3*a+3 + ((3*n+1+2) + ((3*n+1) + (3*(2*n+1)+1)))

/-- Only the raw bit word is initially present. All other registers start
empty. Even the original non-unary x bits are consumed, preserved in order,
and charged while constructing the pinned verifier prefix. -/
theorem split_runs (C d : Nat) (x file : Word) :
    split.Run (st (preludeWord C d x++file) [] [] 0) (framingCost (width C d x) x.length)
      (GateWalk.clean (tableauWidth C d x) 0 0 file [] (known x)) := by
  let a := width C d x
  let n := x.length
  let raw := x++file
  let buffer := x.reverse ++ (false::marks n)
  let w := tableauWidth C d x
  have A := witness a (marks n++false::raw) [] [] 0
  have A0 : st (marks a++false::(marks n++false::raw)) [] [] 0=st (preludeWord C d x++file) [] [] 0 := by
    simp [a,n,raw,preludeWord,known,List.append_assoc]
  rw [A0,Nat.zero_add] at A
  have B := knownLoop n raw 0 a
  simp only [Nat.zero_add] at B
  have C' := delim_run raw (marks n) (marks n) (a+n)
  have D := payload x file (false::marks n) (a+n+1)
  have wid : a+n+1+x.length=w := by
    dsimp [w,tableauWidth,a,n,known];simp only [List.length_append,marks_len,List.length_cons];omega
  rw [wid] at D
  have E := move_run (3:Bank 12) 12 (by decide) (st file [] buffer w)
  have rev : buffer.reverse=known x := by simp [buffer,known,n,List.reverse_append,marks_rev,List.append_assoc]
  have len : buffer.length=2*n+1 := by simp [buffer,n];omega
  change (move 3 12).Run _ (3*buffer.length+1) (put (put (st file [] buffer w) 3 []) 12 (buffer.reverse++[])) at E
  rw [List.append_nil,rev,len] at E
  have out : put (put (st file [] buffer w) 3 []) 12 (known x)=GateWalk.clean w 0 0 file [] (known x) := by
    funext i;fin_cases i <;> rfl
  rw [out] at E
  exact seq_run A (seq_run (seq_run B C') (seq_run D E))

end WidthPaper.FinalHard.RawTableau.InputFraming
#print axioms WidthPaper.FinalHard.RawTableau.InputFraming.split_runs
