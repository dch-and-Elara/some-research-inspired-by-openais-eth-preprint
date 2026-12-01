import CounterStack
import RawTableauJoin
import Paper7.WordMultiTapeUniformTableau

namespace WidthPaper.FinalHard.RawTableau.GateSeed
open WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.FinalHard.RawTableau.CounterStack
open Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter

set_option autoImplicit false

variable {d : Nat} {Z : Type}

private abbrev L (d : Nat) := (1+d)+2
private def ireg (d : Nat) (j : Fin (1+d)) : Bank (L d) := ⟨4+j.val,by have:=j.isLt;dsimp [L];omega⟩
private def bank (d : Nat) (j : Fin 4) : Bank (L d) := ⟨j.val,by have:=j.isLt;dsimp [L];omega⟩
private abbrev inp (d : Nat) := bank d 0
private abbrev finalOut (d : Nat) := bank d 1
private abbrev scratchOut (d : Nat) := bank d 2
private abbrev saved (d : Nat) := bank d 3

private theorem ij {d : Nat} (j : Fin (1+d)) (i : Fin 4) : ireg d j ≠ bank d i := by
  intro bad;have he:=congrArg Fin.val bad; change 4+j.val=i.val at he;have:=i.isLt;omega
private theorem banks {d : Nat} {i j : Fin 4} (h : i≠j) : bank d i ≠ bank d j :=
  fun eq => h (Fin.ext (congrArg (fun u : Bank (L d) => u.val) eq))
private def layout (d : Nat) : Layout (1+d) (L d) where
  reg := ireg d
  inj := by intro i j he;apply Fin.ext;have eq:=congrArg Fin.val he;change 4+i.val=4+j.val at eq;omega
  out := scratchOut d
  sep := fun i => ij i _

private def dest (d : Nat) (j : Bank (L d)) : Option (Bool → Bool) :=
  if j=saved d then some id else if j=ireg d 0 then some (fun _=>true) else none
private def start (d : Nat) (x : Word) (i : Bank (L d)) : Word :=
  if i.val=0 then x else []
private def got (d : Nat) (x : Word) :=
  scanned (inp d) (dest d) (start d x) x []
private def seeded (d : Nat) (x : Word) := put (got d x) (ireg d 0) (marks (x.length-1))
private theorem got_saved (x : Word) : got d x (saved d) = x.reverse := by
  unfold got scanned dest
  rw [if_neg (banks (by decide : (3:Fin 4) ≠ 0)),if_pos rfl]
  simp [start,bank]
private theorem got_heap (x : Word) : got d x (ireg d 0) = marks x.length := by
  unfold got scanned dest
  rw [if_neg (ij _ _),if_neg (ij _ _),if_pos rfl]
  simp [start,ireg,marks]
private theorem got_j (x : Word) (j : Fin (1+d)) (z : j≠0) :
    got d x (ireg d j)=[] := by
  have h : ireg d j≠ireg d 0 := fun he => z ((layout d).inj he)
  unfold got scanned dest
  rw [if_neg (ij _ _),if_neg (ij _ _),if_neg h]
  simp [start,ireg]
private theorem got_output (x : Word) (j : Fin 4) (h0 : j≠0) (h3 : j≠3) :
    got d x (bank d j) = [] := by
  unfold got scanned dest
  rw [if_neg (banks h0),if_neg (banks h3),if_neg (ij _ _).symm]
  have hh : j.val≠0 := by intro he; exact h0 (Fin.ext he)
  simp [start,bank,hh]

private theorem seeded_matches (enc : Z → Word) (x : Word) (n : Nat) (len : x.length=n+1) :
    Matches (layout d) enc [] ⟨rawValues d (fun _ : Fin 1 => n), []⟩ (seeded d x) := by
  constructor
  · intro j
    change seeded d x (ireg d j) = marks (rawValues d (fun _ : Fin 1=>n) j)
    by_cases z : j=0
    · subst j;rw [seeded,put_here,len];simp [rawValues]
    · have h : ireg d j≠ireg d 0 := fun he => z ((layout d).inj he)
      have hz : ¬j.val<1 := by intro small;apply z;apply Fin.ext;change j.val=0;omega
      rw [seeded,put_other _ h,got_j _ _ z];simp [rawValues,hz]
  · change seeded d x (scratchOut d) = _
    rw [seeded,put_other _ (ij _ _).symm,got_output _ _ (by decide) (by decide)]
    rfl

private theorem seed_runs (x : Word) :
    (seq (all (inp d) (dest d)) (changeOne (ireg d 0) .pop)).Run
      (start d x) ((3*x.length+1)+2) (seeded d x) := by
  have r1 := all_run (inp d) (dest d) (start d x)
  change (all (inp d) (dest d)).Run (start d x) (3*x.length+1) (got d x) at r1
  have r2 := changeOne_run (ireg d 0) .pop (got d x)
  rw [got_heap] at r2
  have e : StackOp.pop.apply (marks x.length) = marks (x.length-1) := by cases x.length <;> rfl
  rw [e] at r2;exact seq_run r1 r2


private theorem bank_write_bound {K : Nat} {B : Block K} {q s n f} (run : B.Exec q s n f)
    (j : Bank K) : (f j).length ≤ (s j).length+n := by
  induction run with
  | done a => omega
  | @step q q' s op t out act rest ih =>
    have step := (op j).length_apply_le (s j)
    change (out j).length ≤ ((op j).apply (s j)).length+t at ih
    omega

def runPrinter (P : Printer Z 1) (enc : Z → Word) : Block (L P.scratch) :=
  let d := P.scratch
  seq (seq (all (inp d) (dest d)) (changeOne (ireg d 0) .pop))
    (seq (Code (layout d) enc (sourceCode P))
      (seq (move (scratchOut d) (finalOut d)) (move (saved d) (finalOut d))))

/-- The raw packet has n+1 bits, so one removed mark gives exactly the unary
dimension n required by the historical multi-tape writer. Raw bits are saved
as they are scanned. The same physical output contains the original packet,
followed by the forward stream, with every reversal and copy charged. -/
theorem runPrinter_runs (P : Printer Z 1) (enc : Z → Word) (b : Nat)
    (size : ∀ z, (enc z).length ≤ b) (x : Word) (n : Nat) (len : x.length=n+1) :
    ∃ t ≤ 6*x.length+4*((2*b+3)*P.fee.eval n)+5,
      (Program.primitive (runPrinter P enc).machine).Runs x t
        (x ++ (P.text (fun _ => n)).flatMap enc) := by
  let d := P.scratch
  let f := (P.text (fun _ => n)).flatMap enc
  obtain ⟨cost,cap,rr⟩ := Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.costed P (fun _=>n) n (fun _=>le_rfl)
  obtain ⟨t,small,u,run,m,free⟩ :=
    CounterStack.costed (lay:=layout d) size rr [] (seeded d x) (seeded_matches enc x n len)
  have uo : u (scratchOut d) = f.reverse := by
    have eq := m.out
    change u (scratchOut d)= f.reverse++[] at eq; simpa only [List.append_nil] using eq
  have H (j : Fin 4) (h2 : j≠2) : u (bank d j) = (seeded d x) (bank d j) :=
    free _ (banks h2) (fun r => (ij r j).symm)
  have fout : u (finalOut d) = [] := by
    rw [H 1 (by decide),seeded,put_other _ (ij _ _).symm,got_output _ _ (by decide) (by decide)]
  have us : u (saved d) = x.reverse := by
    rw [H 3 (by decide),seeded,put_other _ (ij _ _).symm,got_saved]
  let v := put (put u (scratchOut d) []) (finalOut d) f
  have ef : (u (scratchOut d)).reverse ++ u (finalOut d) = f := by rw [uo,fout,List.reverse_reverse,List.append_nil]
  have h1 := move_run (scratchOut d) (finalOut d) (banks (by decide : (1:Fin 4)≠2)) u
  rw [ef,uo,List.length_reverse] at h1
  have hv : v (saved d) = x.reverse := by
    unfold v
    rw [put_other _ (banks (by decide : (3:Fin 4)≠1)),put_other _ (banks (by decide : (3:Fin 4)≠2)),us]
  have htarget : v (finalOut d) = f := put_here .. 
  have h2 := move_run (saved d) (finalOut d) (banks (by decide : (1:Fin 4)≠3)) v
  rw [hv,htarget,List.reverse_reverse,List.length_reverse] at h2
  have src := seed_runs (d:=d) x
  let u' := put (put v (saved d) []) (finalOut d) (x++f)
  have all : (runPrinter P enc).Run (start d x)
      ((3*x.length+1+2)+(t+((3*f.length+1)+(3*x.length+1)))) u' :=
    seq_run src (seq_run run (seq_run h1 h2))
  have so : seeded d x (scratchOut d)=[] := by
    rw [seeded,put_other _ (ij _ _).symm,got_output _ _ (by decide) (by decide)]
  have hlen := bank_write_bound run (scratchOut d)
  rw [uo,so,List.length_reverse] at hlen
  change f.length ≤ 0+t at hlen
  have ht := small.trans (Nat.mul_le_mul_left _ cap)
  refine ⟨((3*x.length+1+2)+(t+((3*f.length+1)+(3*x.length+1)))),by omega,Program.Runs.primitive ?_⟩
  have hi : (runPrinter P enc).machine.initial x =
      ⟨(runPrinter P enc).entry,start d x⟩ := rfl
  rw [hi]
  have out := all.physical
  change (runPrinter P enc).machine.Runs _ _ (u' (finalOut d)) at out
  simpa [u'] using out

def symbolBits (z : Paper7.WordSimulation.MultiTape.RelativeSSA.Sym) : Word :=
  List.ofFn (Paper7.WordSimulation.MultiTape.RelativeSSA.digits z)

theorem symbolBits_length (z) : (symbolBits z).length = 18 := List.length_ofFn

open Paper7.WordSimulation.MultiTape
open Paper7.WordSimulation.MultiTape.UniformTableau

def gateWriter (V : Paper7.ReductionLanguages.Verifier) :=
  Fixed.writer V.decider.machine V.decider.control (WidthPaper.VII.verifierClock V)
def rawGates (V : Paper7.ReductionLanguages.Verifier) (n : Nat) :=
  Fixed.gates V.decider.machine V.decider.control (WidthPaper.VII.verifierClock V) n
def rawFile (V : Paper7.ReductionLanguages.Verifier) (n : Nat) : Word :=
  (RelativeSSA.file (rawGates V n)).flatMap symbolBits

theorem gateFile_runs (V : Paper7.ReductionLanguages.Verifier) (x : Word) (n : Nat) (len : x.length=n+1) :
    ∃ t ≤ 6*x.length+4*(39*(gateWriter V).fee.eval n)+5,
      (Program.primitive (runPrinter (gateWriter V) symbolBits).machine).Runs x t (x++rawFile V n) := by
  obtain ⟨t,ht,hr⟩ := runPrinter_runs (gateWriter V) symbolBits 18
    (fun z => (symbolBits_length z).le) x n len
  have h : (gateWriter V).text (fun _ => n) = RelativeSSA.file (rawGates V n) := RelativeSSA.printed_raw ..
  rw [h] at hr;exact ⟨t,ht,hr⟩

end WidthPaper.FinalHard.RawTableau.GateSeed
#print axioms WidthPaper.FinalHard.RawTableau.GateSeed.gateFile_runs
