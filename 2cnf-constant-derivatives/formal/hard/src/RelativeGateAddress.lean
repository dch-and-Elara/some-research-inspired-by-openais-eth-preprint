import HardRelativeSAT
import PinnedTableauSAT
import CanonicalMeasuredWidth

set_option autoImplicit false

namespace WidthPaper.FinalHard.RawTableau.GateFields

open Paper7 Paper7.CircuitEncoding Paper7.WordSimulation
open Paper7.WordSimulation.MultiTape.RelativeSSA
open WidthPaper.VII WidthPaper.VII.RelativeFile

abbrev RawRow := List (Nat × Bool)
abbrev RawRows := List RawRow

/-- At j prior LUT records, r is a newest-first *relative* address; the
output formula numbers all gate variables newest-first in the FINAL table.
Primary wires retain their frozen IDs. Out-of-range wires select fixed false. -/
def addr (w m j r : Nat) : Nat :=
  if r < j then w+(m-j)+r else if r-j < w then w-1-(r-j) else w+m

def outAddr (w m j : Nat) := w+(m-(j+1))

def gateRows (w m j : Nat) (g : Gate) : RawRows :=
  [(false,false),(false,true),(true,false),(true,true)].map (fun uv =>
    [(addr w m j g.x,!uv.1),(addr w m j g.y,!uv.2),
      (outAddr w m j,MultiTape.Interpreter.truth g.lut uv.1 uv.2)])

def rowsFrom (w m : Nat) : Nat → List Gate → RawRows
  | _, [] => []
  | j, g::rest => gateRows w m j g ++ rowsFrom w m (j+1) rest

def wire {w n : Nat} (offset : Nat) : Wire (Fin w) n → Nat
  | .inl i => i.val
  | .inr j => w+offset+j.val

theorem wire_lift {w n : Nat} (offset : Nat) (a : Wire (Fin w) n) :
    wire offset (lift a) = wire (offset+1) a := by
  cases a with
  | inl i => rfl
  | inr j => change w+offset+(j.val+1)=w+(offset+1)+j.val; omega

theorem addr_succ (w m j r : Nat) (lt : j < m) :
    addr w m (j+1) (r+1) = addr w m j r := by
  by_cases h : r < j
  · have h' : r+1 < j+1 := by omega
    simp only [addr,h,if_true,h']; omega
  · have h' : ¬ r+1 < j+1 := by omega
    have e : r+1-(j+1) = r-j := by omega
    simp only [addr,h,if_false,h',e]

def Matched {w : Nat} (m j : Nat) (p : Prefix w) : Prop :=
  ∀ r, wire (m-j) (p.address r) = addr w m j r

theorem initial_matched (w m : Nat) : Matched m 0 (initial w) := by
  intro r
  by_cases h : r < w <;> simp [initial,wire,addr,h]

theorem emit_matched {w m j : Nat} (p : Prefix w) (g : Gate) (h : Matched m j p) (lt : j<m) :
    Matched m (j+1) (emitGate p g) := by
  intro r
  cases r with
  | zero => simp [emitGate,addr,wire]
  | succ r =>
    change wire (m-(j+1)) (lift (p.address r)) = addr w m (j+1) (r+1)
    rw [wire_lift,show m-(j+1)+1 = m-j by omega,addr_succ _ _ _ _ lt,h r]

theorem finalAddress {w m j : Nat} (p : Prefix w) (gs : List Gate) (total : j+gs.length=m)
    (h : Matched m j p) : Matched m m (compile p gs) := by
  induction gs generalizing p j with
  | nil => simp only [List.length_nil,Nat.add_zero] at total; subst j; exact h
  | cons g gs ih =>
    change Matched m m (compile (emitGate p g) gs)
    simp only [List.length_cons] at total
    exact ih (emitGate p g) (j:=j+1) (by omega) (emit_matched p g h (by omega))

def project {w n : Nat} (offset : Nat) (rows : DefinitionalCNF.CNF (Wire (Fin w) n)) : RawRows :=
  rows.map (List.map (fun lit => (wire offset lit.1,lit.2)))

theorem project_lift {w n : Nat} (offset : Nat) (cs : DefinitionalCNF.CNF (Wire (Fin w) n)) :
    project offset (DefinitionalCNF.rename lift cs) = project (offset+1) cs := by
  simp [project,DefinitionalCNF.rename,List.map_map,Function.comp_def,wire_lift]

theorem base_step {w m j : Nat} (p : Prefix w) (g : Gate) (h : Matched m j p) (lt : j < m) :
    project (m-(j+1)) (base (emitGate p g).table) =
      project (m-j) (base p.table) ++ gateRows w m j g := by
  change project (m-(j+1)) (DefinitionalCNF.rename lift (base p.table) ++
    clauses (.binary (MultiTape.Interpreter.truth g.lut) (p.address g.x) (p.address g.y))) = _
  have ha : ∀ (a b : DefinitionalCNF.CNF (Wire (Fin w) (p.gates+1))),
    project (m-(j+1)) (a++b) = project (m-(j+1)) a ++ project (m-(j+1)) b :=
    fun a b => List.map_append
  rw [ha,project_lift,show m-(j+1)+1=m-j by omega]
  apply congrArg _
  have hv : ∀ r, wire (m-(j+1)) (lift (p.address r)) = addr w m j r := by
    intro r
    rw [wire_lift,show m-(j+1)+1=m-j by omega,h r]
  simp [clauses,project,gateRows,hv,outAddr]
  rfl

/-- Exact order, sign and relative address in every gate record. -/
theorem base_all {w m j : Nat} (p : Prefix w) (gs : List Gate) (total : j+gs.length=m)
    (h : Matched m j p) : project 0 (base (compile p gs).table) =
      project (m-j) (base p.table) ++ rowsFrom w m j gs := by
  induction gs generalizing p j with
  | nil =>
    change project 0 (base p.table) = _
    simp only [List.length_nil,Nat.add_zero] at total
    subst j; simp [rowsFrom]
  | cons g gs ih =>
    change project 0 (base (compile (emitGate p g) gs).table) = _
    simp only [List.length_cons] at total
    have lt : j < m := by omega
    rw [ih (emitGate p g) (j:=j+1) (by omega) (emit_matched p g h lt),base_step p g h lt]
    simp [rowsFrom,List.append_assoc]

theorem initial_rows (w m : Nat) : project m (base (initial w).table) = [[(w+m,false)]] := by
  simp [project,base,initial,clauses,wire,DefinitionalCNF.rename]

#print axioms finalAddress
#print axioms base_all
#print axioms initial_rows

end WidthPaper.FinalHard.RawTableau.GateFields

