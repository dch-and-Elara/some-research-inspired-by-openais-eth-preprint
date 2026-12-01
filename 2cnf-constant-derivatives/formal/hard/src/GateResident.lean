import GateAddressMachine
import GateFieldsLUTDispatch
namespace WidthPaper.FinalHard.RawTableau.Resident
open WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.StackWire
open Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
open RawTableau.CounterStack RawTableau.AddressMachine
set_option autoImplicit false

variable {k d h Q : Nat}
private def attrReg (args : Fin k ↪ Bank d) (small : h ≤ Q) (i : Fin (k+h)) : Bank (d+Q+2) :=
  if p:i.val<k then firstBanks d Q (args ⟨i.val,p⟩)
  else nextBanks d Q ⟨i.val-k,by have:=i.isLt;omega⟩

def layout (args : Fin k ↪ Bank d) (dst : Bank d) (sep : ∀ i,args i≠dst)
    (small : h ≤ Q) : Layout (k+h) (d+Q+2) where
  reg := attrReg args small
  inj := by
    intro i j eq
    by_cases a : i.val<k <;> by_cases b : j.val<k
    · rw [attrReg,dif_pos a,attrReg,dif_pos b] at eq
      exact Fin.ext (congrArg (fun z : Fin k => z.val) (args.injective ((firstBanks d Q).injective eq)))
    · rw [attrReg,dif_pos a,attrReg,dif_neg b] at eq
      exact False.elim (bank_groups_disjoint _ _ eq)
    · rw [attrReg,dif_neg a,attrReg,dif_pos b] at eq
      exact False.elim (bank_groups_disjoint _ _ eq.symm)
    · rw [attrReg,dif_neg a,attrReg,dif_neg b] at eq
      have v := congrArg Fin.val ((nextBanks d Q).injective eq)
      change i.val-k=j.val-k at v; exact Fin.ext (by omega)
  out := firstBanks d Q dst
  sep := by
    intro i
    by_cases a : i.val<k
    · rw [attrReg,dif_pos a]; exact fun eq =>sep _ ((firstBanks d Q).injective eq)
    · rw [attrReg,dif_neg a]; exact (bank_groups_disjoint _ _).symm

def blank (Q : Nat) : Store Q := fun _=>[]

def resident (P : Printer Unit k) (args : Fin k ↪ Bank d) (dst : Bank d)
    (sep : ∀ i,args i≠dst) (small : P.scratch ≤ Q) : Block (d+Q+2) :=
  embedded P (layout args dst sep small)

theorem resident_runs (P : Printer Unit k) (args : Fin k ↪ Bank d) (dst : Bank d)
    (sep : ∀ i,args i≠dst) (small : P.scratch ≤ Q) (v : Fin k → Nat) (N : Nat)
    (cap : ∀ i, v i≤N) (s : Store d) (argsIn : ∀ i,s (args i)=marks (v i)) :
    ∃ t ≤ 5*P.fee.eval N, (resident P args dst sep small).Run (twoStores s (blank Q)) t
      (twoStores (put s dst (marks (P.text v).length++s dst)) (blank Q)) := by
  let A := layout args dst sep small
  have reg (i : Fin (k+P.scratch)) : twoStores s (blank Q) (A.reg i)=marks (rawValues P.scratch v i) := by
    change twoStores s (blank Q) (attrReg args small i)=_
    by_cases h : i.val<k
    · rw [attrReg,dif_pos h,twoStores_left,rawValues,dif_pos h];exact argsIn _
    · rw [attrReg,dif_neg h,twoStores_right,rawValues,dif_neg h];rfl
  obtain ⟨t,ht,run⟩ := embedded_runs P A v N cap _ reg
  change (embedded P A).Run _ t (put (twoStores s (blank Q)) (firstBanks d Q dst)
    (marks (P.text v).length++twoStores s (blank Q) (firstBanks d Q dst))) at run
  rw [twoStores_left,twoStores_put_first] at run;exact ⟨t,ht,run⟩

def inputs (left : Bool) : Fin 4 ↪ Bank 12 :=
  if left then ⟨![5,6,7,2],by decide⟩ else ⟨![5,6,7,3],by decide⟩

def addressSpace := max predPrinter.scratch outPrinter.scratch

def readyPred (left : Bool) (dst : Bank 12) (hd : ∀ i, inputs left i≠dst) :
    Block (12+addressSpace+2) := resident predPrinter (inputs left) dst hd (Nat.le_max_left ..)

def readyOut : Block (12+addressSpace+2) :=
  resident outPrinter (inputs true) 11 (by decide) (Nat.le_max_right ..)

theorem readyPred_runs (left : Bool) (dst : Bank 12) (hd : ∀ i,inputs left i≠dst)
    (v : Fin 4→Nat) (N : Nat) (cap : ∀i,v i≤N) (s : Store 12)
    (hv : ∀i,s (inputs left i)=marks (v i)) :
    ∃ t ≤ 5*predPrinter.fee.eval N, (readyPred left dst hd).Run (twoStores s (blank addressSpace)) t
      (twoStores (put s dst (marks (GateFields.addr (v 0) (v 1) (v 2) (v 3))++s dst)) (blank addressSpace)) := by
  simpa only [pred_text,List.length_replicate] using
    resident_runs predPrinter (inputs left) dst hd (Nat.le_max_left ..) v N cap s hv

theorem readyOut_runs (v : Fin 4→Nat) (N : Nat) (cap : ∀i,v i≤N) (s : Store 12)
    (hv : ∀i,s (inputs true i)=marks (v i)) :
    ∃ t ≤ 5*outPrinter.fee.eval N, readyOut.Run (twoStores s (blank addressSpace)) t
      (twoStores (put s 11 (marks (GateFields.outAddr (v 0) (v 1) (v 2))++s 11)) (blank addressSpace)) := by
  simpa only [out_text,List.length_replicate] using
    resident_runs outPrinter (inputs true) 11 (by decide) (Nat.le_max_right ..) v N cap s hv

end WidthPaper.FinalHard.RawTableau.Resident
#print axioms WidthPaper.FinalHard.RawTableau.Resident.readyPred_runs
#print axioms WidthPaper.FinalHard.RawTableau.Resident.readyOut_runs
