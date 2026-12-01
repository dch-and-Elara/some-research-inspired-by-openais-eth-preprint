import CompactGateReader
namespace WidthPaper.FinalHard.RawTableau.CompactGate
open WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.Normalize WidthPaper.ReductionComplete.StackWire
open Paper7.WordSimulation.MultiTape
set_option autoImplicit false

def marked {K : Nat} (i : Bank K) (v : Tops K) : Bool := v i == some true

/-- Skip a self-delimited unary address on the *specified* work stack. -/
def skipOrdinal {K : Nat} (i : Bank K) : Block K :=
  seq (loop (marked i) (seq (changeOne i .pop) (changeOne i .pop))) (changeOne i .pop)

private theorem skipBody {K} (i : Bank K) (n : Nat) (s : Store K) (rest : Word) :
    (loop (marked i) (seq (changeOne i .pop) (changeOne i .pop))).Run
      (put s i (ordinalField n++rest)) (5*n+1) (put s i (false::rest)) := by
  induction n with
  | zero =>
    exact loop_done (by simp [marked,tops,put,ordinalField,marks,ReadTwo.StackLookup.field])
  | succ n ih =>
    let u := ordinalField n++rest
    let a := put s i (true::true::u)
    let b := put s i (true::u)
    have A : (changeOne i .pop).Run a 2 b := by
      simpa [a,b,StackOp.apply] using changeOne_run i .pop a
    have B : (changeOne i .pop).Run b 2 (put s i u) := by
      simpa [b,StackOp.apply] using changeOne_run i .pop b
    have test_ : marked i (tops a) = true := by simp [marked,tops,a]
    have R := loop_step test_ (seq_run A B) ih
    have clock : 2+2+(5*n+1)+1=5*(n+1)+1 := by omega
    exact clock ▸ R

theorem skipOrdinal_runs {K : Nat} (i : Bank K) (n : Nat) (s : Store K) (rest : Word)
    (h : s i=ordinalField n++rest) :
    (skipOrdinal i).Run s (5*n+3) (put s i rest) := by
  have a := skipBody i n s rest
  rw [←h,put_same] at a
  have b := changeOne_run i .pop (put s i (false::rest))
  simp only [put_here,StackOp.apply,List.tail_cons,put_again] at b
  have clk : 5*n+1+2=5*n+3 := by omega
  exact clk ▸ seq_run a b

def bumpGate {K : Nat} (i count : Bank K) : Block K :=
  seq (skipOrdinal i) (seq (skipOrdinal i) (seq (skipOrdinal i) (changeOne count (.push true))))

def countGateCost (g : RelativeSSA.Gate) := 5*(g.x+g.y+g.lut.val)+11

theorem bumpGate_runs {K : Nat} (i count : Bank K) (ne : count ≠ i)
    (s : Store K) (g : RelativeSSA.Gate) (rest : Word) (h : s i=encodedGate g++rest) :
    (bumpGate i count).Run s (countGateCost g) (put (put s i rest) count (true :: s count)) := by
  let ux := ordinalField g.y++(ordinalField g.lut.val++rest)
  let uy := ordinalField g.lut.val++rest
  have a := skipOrdinal_runs i g.x s ux (by simpa [encodedGate,ux,List.append_assoc] using h)
  have b := skipOrdinal_runs i g.y (put s i ux) uy (by rw [put_here])
  have c := skipOrdinal_runs i g.lut.val (put s i uy) rest (by rw [put_here])
  simp only [put_again] at b c
  have e := changeOne_run count (.push true) (put s i rest)
  rw [put_other s ne] at e
  have run := seq_run a (seq_run b (seq_run c e))
  have clk : 5*g.x+3+(5*g.y+3+(5*g.lut.val+3+2))=countGateCost g := by unfold countGateCost;omega
  exact clk ▸ run

def countAll {K : Nat} (i count : Bank K) : Block K := loop (nonempty i) (bumpGate i count)

def countCost (gs : List RelativeSSA.Gate) := (gs.map countGateCost).sum + gs.length + 1

theorem countAll_runs {K : Nat} (i count : Bank K) (ne : count≠i)
    (gs : List RelativeSSA.Gate) (s : Store K) (h : s i=gs.flatMap encodedGate) :
    (countAll i count).Run s (countCost gs)
      (put (put s i []) count (marks gs.length++s count)) := by
  induction gs generalizing s with
  | nil =>
    have hx : s i=[] := h
    have same : put (put s i []) count (marks 0++s count)=s := by
      rw [←hx,put_same];exact put_same _ _
    change (countAll i count).Run s 1 (put (put s i []) count (marks 0++s count))
    rw [same];exact loop_done (by simp [nonempty,tops,hx])
  | cons g gs ih =>
    let tail := gs.flatMap encodedGate
    let m := put (put s i tail) count (true::s count)
    have e : s i = encodedGate g ++ tail := h
    have a := bumpGate_runs i count ne s g tail e
    have inp : m i=tail := by simp [m,put,Ne.symm ne]
    have b := ih m inp
    have eq : put (put m i []) count (marks gs.length++m count) =
        put (put s i []) count (marks (g::gs).length++s count) := by
      funext j
      by_cases jc : j=count
      · subst j;rw [put_here,put_here];simp only [m,put_here,List.length_cons]
        change marks gs.length ++ (marks 1++s count) = marks (gs.length+1) ++ s count
        rw [←List.append_assoc,marks_concat]
      · by_cases ji : j=i
        · subst j; simp [put,Ne.symm ne]
        · simp [put,jc,ji,m]
    rw [eq] at b
    have live : nonempty i (tops s) = true := by
      unfold nonempty tops;rw [e]
      unfold encodedGate;cases g.x <;> rfl
    have run := loop_step live a b
    have clk : countGateCost g+countCost gs+1=countCost (g::gs) := by
      simp [countCost,List.sum_cons];omega
    exact clk ▸ run

/-- Preserve the forward gate tape on stack zero while counting on a second
physical stack. All work/reversals are charged. No unbilled list length primitive. -/
def preserveCount : Block 12 := seq (copyForward 0 13 1) (countAll 13 6)

theorem preserveCount_runs (gs : List RelativeSSA.Gate) (s : Store 12)
    (inp : s 0=gs.flatMap encodedGate) (aux : s 13=[]) (tmp : s 1=[]) :
    preserveCount.Run s (6*(s 0).length+2+countCost gs) (put s 6 (marks gs.length++s 6)) := by
  have a := copyForward_runs (0:Bank 12) 13 1 (by decide) (by decide) (by decide) s tmp
  rw [aux,List.append_nil] at a
  let m := put s 13 (s 0)
  have b := countAll_runs (13:Bank 12) 6 (by decide) gs m (by change put s 13 (s 0) 13=_;rw [put_here,inp])
  have eq : put (put m 13 []) 6 (marks gs.length++m 6)=put s 6 (marks gs.length++s 6) := by
    change put (put (put s 13 (s 0)) 13 []) 6 (marks gs.length++ (put s 13 (s 0)) 6)=_
    rw [put_again,←aux,put_same,put_other _ (by decide : (6:Bank 12)≠13)]
  rw [eq] at b;exact seq_run a b

end WidthPaper.FinalHard.RawTableau.CompactGate
#print axioms WidthPaper.FinalHard.RawTableau.CompactGate.preserveCount_runs
