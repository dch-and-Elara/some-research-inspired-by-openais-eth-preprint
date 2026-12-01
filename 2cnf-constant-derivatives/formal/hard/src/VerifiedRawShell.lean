import UnifiedPlacement
import GateInputFrame
import GateFramingBytes

namespace WidthPaper.FinalHard.RawTableau.Shell
open WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.StackWire WidthPaper.ReductionComplete.Normalize
open WidthPaper.VII WidthPaper.Emitter
open RawTableau.GateFields RawTableau.Framing RawTableau.Unified
open Paper7.ReductionLanguages (Verifier)
set_option autoImplicit false
set_option maxHeartbeats 1800000

def Work (V : Verifier) := 12+GateWalk.Work+Framing.K+(12+(srcPort V).scratch+2)+GateWalk.AW
private theorem h12 (V : Verifier) : 12≤Work V := by unfold Work;omega
private theorem hwalk (V : Verifier) : GateWalk.Work≤Work V := by unfold Work;omega
private theorem hhead (V : Verifier) : Framing.K≤Work V := by unfold Work;omega
private theorem hoff (V : Verifier) : 12+(srcPort V).scratch+2≤Work V := by unfold Work;omega
private theorem haddr (V : Verifier) : GateWalk.AW≤Work V := by unfold Work;omega
def body (V : Verifier) : Block (Work V) :=
  seq (place (h12 V) InputFraming.split) (seq (place (h12 V) CompactGate.preserveCount)
  (seq (place (hhead V) Framing.pre) (seq (place (hwalk V) GateWalk.rest)
  (seq (place (hoff V) (rawPort V)) (seq (place (haddr V) makeOutputId) (place (hhead V) Framing.post))))))
def finish (V : Verifier) : Block (Work V) := seq (body V) (place (h12 V) (move 8 1))

def stageFee (V : Verifier) (a n w m l f registry : Nat) (counting : Nat) :=
  InputFraming.framingCost a n + ((6*f+2+counting) +
  (headClock (w+m+l) + (((GateWalk.stepFee (w+f)+1)*f+1) +
  (5*(srcPort V).fee.eval w + (5*AddressMachine.predPrinter.fee.eval (w+m+specOffset V w) +
  (unitCost registry+(l*(unitCost l+6)+1)))))))

private theorem place12 (V : Verifier) {p : Block 12} {s u : Store 12} {t : Nat} (r : p.Run s t u) :
    (place (h12 V) p).Run (pad s) t (pad u) := by
  apply placed (le_refl 12);simpa only [pad_base] using r

private theorem place1 {Q : Nat} {p : Block (12+Q+2)} {s u : Store 12} {t : Nat}
    (V : Verifier) (fit : 12+Q+2 ≤ Work V)
    (r : p.Run (twoStores s (fun _ : Bank Q=>[])) t (twoStores u (fun _=>[]))) :
    (place fit p).Run (pad s) t (pad u) := by
  apply placed (show 12≤12+Q+2 by omega); simpa only [base_blank] using r

private theorem placeWalk {s u : Store 12} {t : Nat} (V : Verifier)
    (r : GateWalk.rest.Run (GateWalk.pack s) t (GateWalk.pack u)) :
    (place (hwalk V) GateWalk.rest).Run (pad s) t (pad u) := by
  apply placed (show 12≤GateWalk.Work by dsimp only [GateWalk.Work,GateWalk.AW];omega)
  simpa only [pack_pad] using r

def fileFor (V : Verifier) (C d : Nat) (x : Word) :=
  (GateSeed.rawGates V (tableauWidth C d x)).flatMap CompactGate.encodedGate
def price (V : Verifier) (C d : Nat) (x : Word) :=
  let w:=tableauWidth C d x
  let gs:=GateSeed.rawGates V w
  let m:=gs.length
  stageFee V (width C d x) x.length w m (known x).length
    (fileFor V C d x).length (addr w m m (specOffset V w)) (CompactGate.countCost gs)

theorem body_runs (V : Verifier) (C d : Nat) (x : Word) :
    ∃ t ≤ price V C d x, ∃ s : Store 12,
      (body V).Run (pad (InputFraming.st (CompactGate.packet V C d x) [] [] 0)) t (pad s) ∧
      s 1=[] ∧ s 8=(fieldsWire (canonicalSATFields (preparedFormula V C d x))).reverse := by
  let w:=tableauWidth C d x
  let gs:=GateSeed.rawGates V w
  let m:=gs.length
  let xs:=known x
  let f:=fileFor V C d x
  let off:=specOffset V w
  let s0:=GateWalk.clean w 0 0 f [] xs
  let s1:=GateWalk.clean w m 0 f [] xs
  let header:=(fieldsWire (headerFields w m xs.length)).reverse++[]
  let s2:=GateWalk.clean w m 0 f header xs
  let s3:=GateWalk.clean w m m [] (beforePost w gs xs.length []) xs
  let s4:=put s3 2 (marks off)
  let s5:=put s4 9 (marks (addr w m m off))
  let bytes:=fieldsWire (canonicalSATFields (preparedFormula V C d x))
  let last:=pinStore s5 [] (bytes.reverse++[]) xs.length
  have a := InputFraming.split_runs C d x f
  have b := CompactGate.preserveCount_runs gs s0 rfl rfl rfl
  have bshape : put s0 6 (marks gs.length++s0 6)=s1 := by funext i;fin_cases i <;> first | rfl | exact List.append_nil _
  rw [bshape] at b
  obtain ⟨tc,hc,c⟩ := pre_runs s1 w m xs ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl
  have cshape : put s1 8 ((fieldsWire (headerFields w m xs.length)).reverse++s1 8)=s2 := by
    funext i;fin_cases i <;> rfl
  rw [cshape] at c
  obtain ⟨td,hd,dRun⟩ := GateWalk.fullTape w gs header xs
  have dr : GateWalk.rest.Run (GateWalk.pack s2) td (GateWalk.pack s3) := dRun
  obtain ⟨te,he,e⟩ := offset_runs V w s3 rfl rfl
  obtain ⟨tf,hf,ff⟩ := outputId_runs w m off s4 rfl rfl rfl rfl rfl
  obtain ⟨tg,hg,g⟩ := prepared_all_bytes V C d x [] s5 rfl rfl rfl rfl
  have b0 := place12 V a
  have b1 := place12 V b
  have b2 := place1 V (hhead V) c
  have b3 := placeWalk V dr
  have b4 := place1 V (hoff V) e
  have b5 := place1 V (haddr V) ff
  have b6 := place1 V (hhead V) g
  have comb := seq_run b0 (seq_run b1 (seq_run b2 (seq_run b3 (seq_run b4 (seq_run b5 b6)))))
  refine ⟨_,?_,last,comb,rfl,?_⟩
  · change InputFraming.framingCost (width C d x) x.length +
       ((6*f.length+2+CompactGate.countCost gs)+(tc+(td+(te+(tf+tg))))) ≤ _
    change td≤(GateWalk.stepFee (w+f.length)+1)*f.length+1 at hd
    change tg≤unitCost (addr w m m off)+(xs.length*(unitCost xs.length+6)+1) at hg
    change _≤stageFee V (width C d x) x.length w m xs.length f.length _ _
    unfold stageFee
    change _≤InputFraming.framingCost (width C d x) x.length +
      ((6*f.length+2+CompactGate.countCost gs) + (headClock (w+m+xs.length) +
       (((GateWalk.stepFee (w+f.length)+1)*f.length+1)+(5*(srcPort V).fee.eval w +
       (5*AddressMachine.predPrinter.fee.eval (w+m+off)+(unitCost (addr w m m off)+(xs.length*(unitCost xs.length+6)+1)))))))
    omega
  · change bytes.reverse++[]=bytes.reverse;exact List.append_nil _

private theorem pad_index (s : Store 12) (i : Bank 12) (V : Verifier) :
    (pad s : Store (Work V)) (includeBanks (h12 V) i)=s i := by
  change (if h : i.val<14 then s ⟨i.val,h⟩ else [])=s i
  rw [dif_pos i.isLt]

theorem suffix_runs (V : Verifier) (C d : Nat) (x : Word) :
    ∃ t ≤ 4*price V C d x+1,
      (Program.primitive (finish V).machine).Runs (CompactGate.packet V C d x) t
        (fieldsWire (canonicalSATFields (preparedFormula V C d x))) := by
  let raw:=CompactGate.packet V C d x
  let ini:=InputFraming.st raw [] [] 0
  let bytes:=fieldsWire (canonicalSATFields (preparedFormula V C d x))
  obtain ⟨t,ht,s,b,empty,out⟩ := body_runs V C d x
  have moveRun := move_run (8:Bank 12) 1 (by decide) s
  rw [out,List.length_reverse,List.reverse_reverse,empty,List.append_nil] at moveRun
  let fin:=put (put s 8 []) 1 bytes
  have e := place12 V moveRun
  have run := seq_run b e
  have bound := grow_on_bank b (includeBanks (h12 V) (8:Bank 12))
  rw [pad_index,pad_index,out,List.length_reverse] at bound
  change bytes.length≤0+t at bound
  refine ⟨_,by change t+(3*bytes.length+1)≤4*price V C d x+1;omega,.primitive ?_⟩
  have hs : (fun i : Bank (Work V) => if i.val=0 then raw else [])=pad ini := by
    have small (j : Bank 12) : ini j = (if j.val=0 then raw else []) := by
      fin_cases j <;> rfl
    funext i
    by_cases hi : i.val<14
    · unfold pad;rw [dif_pos hi,small]
    · unfold pad;rw [dif_neg hi,if_neg (by omega)]
  have initial_ : (finish V).machine.initial raw=⟨(finish V).entry,pad ini⟩ := by
    rw [←hs];rfl
  rw [initial_]
  have phy := run.physical
  have o : (pad fin : Store (Work V)) ⟨1,by have:=h12 V;omega⟩=bytes := by
    change (pad fin : Store (Work V)) (includeBanks (h12 V) 1)=bytes
    rw [pad_index];exact put_here ..
  exact o ▸ phy

end WidthPaper.FinalHard.RawTableau.Shell
#print axioms WidthPaper.FinalHard.RawTableau.Shell.suffix_runs
