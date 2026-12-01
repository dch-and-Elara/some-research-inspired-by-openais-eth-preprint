import GatePhysicalFields
import AddressGateWriter
import DenseNormalizeRegisters

namespace WidthPaper.FinalHard.RawTableau.CompactGate
open WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.Normalize WidthPaper.ReadTwo
open Paper7.WordSimulation.MultiTape
open Paper7.ReductionLanguages (PolyBound Verifier)
set_option autoImplicit false

/-- Bit format chosen so one physical readTagAt reads exactly one unary coordinate. -/
def code : RelativeSSA.Sym → Word
  | .tick => [true,true]
  | .divider => [false]
  | .finish op => false::ordinalField op.val
  | .blank => []

theorem tick_code (n : Nat) :
    (List.replicate n RelativeSSA.Sym.tick).flatMap code ++ [false] = ordinalField n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (List.replicate (n+1) RelativeSSA.Sym.tick).flatMap code ++ [false] =
      true :: true :: ordinalField n
    rw [List.replicate_succ,List.flatMap_cons,List.append_assoc,ih]
    rfl

theorem ordinal_length (n : Nat) : (ordinalField n).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => change (ordinalField n).length+1+1=2*(n+1)+1; omega

theorem code_bounded (sym : RelativeSSA.Sym) : (code sym).length ≤ 32 := by
  cases sym with
  | tick | divider | blank => decide
  | finish op => change (ordinalField op.val).length+1 ≤ 32; rw [ordinal_length]; have := op.isLt; omega

def encodedGate (g : RelativeSSA.Gate) : Word :=
  ordinalField g.x ++ ordinalField g.y ++ ordinalField g.lut.val

theorem record_exact (g : RelativeSSA.Gate) : (RelativeSSA.record g).flatMap code = encodedGate g := by
  simp only [RelativeSSA.record,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have y := tick_code g.y
  have x := tick_code g.x
  change _ ++ [false] ++ (_ ++ false :: ordinalField g.lut.val) = _
  rw [x]
  unfold encodedGate
  have h : (List.replicate g.y RelativeSSA.Sym.tick).flatMap code ++ false :: ordinalField g.lut.val =
      ordinalField g.y ++ ordinalField g.lut.val := by
    rw [←y,List.append_assoc];rfl
  rw [h,List.append_assoc]

theorem file_exact (gs : List RelativeSSA.Gate) :
    (RelativeSSA.file gs).flatMap code = gs.flatMap encodedGate := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change ((RelativeSSA.record g) ++ RelativeSSA.file gs).flatMap code = _
    rw [List.flatMap_append,record_exact,ih];rfl

def packet (V : Verifier) (C d : Nat) (x : Word) :=
  preludeWord C d x ++ (GateSeed.rawGates V (tableauWidth C d x)).flatMap encodedGate

/-- An alternate literal serialization of the original fixed gate *printer*,
with exactly the gate coordinates that its real execution emits. -/
def rawWriter (V : Verifier) (C d : Nat) : Program :=
  .then (.primitive (prelude C d).machine)
    (.primitive (GateSeed.runPrinter (GateSeed.gateWriter V) code).machine)

theorem rawWriter_runs (V : Verifier) (C d : Nat) :
    ∃ E, (rawWriter V C d).Computes (packet V C d) (fun x => (x.length+2)^E) := by
  obtain ⟨A,q,fee⟩ := (GateSeed.gateWriter V).fee.polynomial
  let cost := preludeTime C d
  have small : PolyBound cost := prelude_poly C d
  have one := small.add (PolyBound.constant 1)
  have term := (PolyBound.constant A).mul (one.pow q)
  have cap := one.add ((((PolyBound.constant 6).mul small).add
    ((PolyBound.constant 4).mul ((PolyBound.constant 67).mul term))).add (PolyBound.constant 5))
  obtain ⟨E,he⟩ := poly_to_pow cap
  refine ⟨E,fun x => ?_⟩
  let n := tableauWidth C d x
  let u := preludeWord C d x
  have pre := prelude_runs C d x
  have len : u.length=n+1 := prelude_length C d x
  obtain ⟨t,ht,gt⟩ := GateSeed.runPrinter_runs (GateSeed.gateWriter V) code 32 code_bounded u n len
  have eq : (GateSeed.gateWriter V).text (fun _ => n) = RelativeSSA.file (GateSeed.rawGates V n) :=
    RelativeSSA.printed_raw ..
  rw [eq,file_exact] at gt
  have hlen : u.length ≤ cost x.length := pre.output_length_le
  have hn : n ≤ cost x.length := by omega
  have upper := (fee n).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left
    (Nat.add_le_add_right hn 1) q))
  refine ⟨_,?_,Program.Runs.then pre gt⟩
  apply le_trans _ (he x.length)
  change cost x.length+1+t ≤ cost x.length+1+
    (6*cost x.length+4*(67*(A*(cost x.length+1)^q))+5)
  omega

/-- Read both actual predecessor distances and the 4-input truth-table opcode
as unary banks. The other ten banks and all subsequent gate bytes are preserved. -/
def readGate : Block 12 :=
  seq (readTagAt 0 1 2 (by decide) (by decide) (by decide))
    (seq (readTagAt 0 1 3 (by decide) (by decide) (by decide))
      (readTagAt 0 1 4 (by decide) (by decide) (by decide)))

def afterRead (s : Store 12) (g : RelativeSSA.Gate) (tail : Word) : Store 12 :=
  put (put (put (put s 0 tail) 2 (marks g.x ++ s 2)) 3 (marks g.y ++ s 3)) 4 (marks g.lut.val ++ s 4)

theorem readGate_runs (s : Store 12) (g : RelativeSSA.Gate) (tail : Word)
    (input : s 0 = encodedGate g ++ tail) :
    readGate.Run s (2*(g.x+g.y+g.lut.val)+6) (afterRead s g tail) := by
  let sy := ordinalField g.y ++ (ordinalField g.lut.val ++ tail)
  let sz := ordinalField g.lut.val ++ tail
  let q := put (put s 0 sy) 2 (marks g.x ++ s 2)
  let r := put (put q 0 sz) 3 (marks g.y ++ s 3)
  have h0 : s 0 = ordinalField g.x ++ sy := by simpa [encodedGate,sy,List.append_assoc] using input
  have a := readTagAt_runs 0 1 2 (by decide) (by decide) (by decide) s (marks g.x) sy h0
  simp only [marks_len,marks_rev] at a
  have h1 : q 0 = ordinalField g.y ++ sz := by rfl
  have b := readTagAt_runs 0 1 3 (by decide) (by decide) (by decide) q (marks g.y) sz h1
  simp only [marks_len,marks_rev] at b
  have by3 : q 3 = s 3 := by rfl
  rw [by3] at b
  have h2 : r 0 = ordinalField g.lut.val ++ tail := by rfl
  have c := readTagAt_runs 0 1 4 (by decide) (by decide) (by decide) r (marks g.lut.val) tail h2
  simp only [marks_len,marks_rev] at c
  have shape : put (put r 0 tail) 4 (marks g.lut.val ++ r 4) = afterRead s g tail := by
    funext i
    fin_cases i <;> rfl
  rw [shape] at c
  have run := seq_run a (seq_run b c)
  have clk : 2*g.x+2+(2*g.y+2+(2*g.lut.val+2))=2*(g.x+g.y+g.lut.val)+6 := by omega
  exact clk ▸ run

end WidthPaper.FinalHard.RawTableau.CompactGate
#print axioms WidthPaper.FinalHard.RawTableau.CompactGate.rawWriter_runs
#print axioms WidthPaper.FinalHard.RawTableau.CompactGate.readGate_runs
