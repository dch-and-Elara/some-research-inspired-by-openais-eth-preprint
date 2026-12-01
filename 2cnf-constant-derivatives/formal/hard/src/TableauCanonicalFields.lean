import RelativeGateAddress
import RawTableauFamily

set_option autoImplicit false

namespace WidthPaper.FinalHard.RawTableau.GateFields

open Paper7 Paper7.CircuitEncoding Paper7.WordSimulation
open Paper7.WordSimulation.MultiTape.RelativeSSA
open WidthPaper.VII WidthPaper.VII.RelativeFile WidthPaper.Emitter WidthPaper.ReductionComplete.Normalize

def numericRows (s : SAT3) : RawRows :=
  s.clauses.map (List.map (fun l => (l.index.val,l.sign)))

def pinRows (known : Word) : RawRows :=
  List.ofFn (fun i : Fin known.length => [(i.val,known.get i)])

def literalRawFields (l : Nat × Bool) : List WidthPaper.Emitter.Field :=
  [.bit l.2,natField l.1]

def rowFields (r : RawRow) : List WidthPaper.Emitter.Field := natField r.length :: r.flatMap literalRawFields

def gateFields (w m j : Nat) (g : Gate) : List WidthPaper.Emitter.Field :=
  (gateRows w m j g).flatMap rowFields

def gateFieldStream (w m : Nat) : Nat → List Gate → List WidthPaper.Emitter.Field
  | _, [] => []
  | j, g::rest => gateFields w m j g ++ gateFieldStream w m (j+1) rest

def outputRow (w m outOffset : Nat) : RawRow := [(addr w m m outOffset,true)]

/-- This list includes *both* unit clauses and the input pins. The counter m
counts LUT records only, so constants occupy the final wire w+m. -/
def pinnedFields (w : Nat) (gs : List Gate) (outOffset : Nat) (known : Word) : List WidthPaper.Emitter.Field :=
  let m := gs.length
  [natField (w+m+1),natField (4*m+2+known.length)] ++
  rowFields [(w+m,false)] ++ gateFieldStream w m 0 gs ++
  rowFields (outputRow w m outOffset) ++ (pinRows known).flatMap rowFields

theorem rowsFrom_length (w m j : Nat) (gs : List Gate) :
    (rowsFrom w m j gs).length = 4*gs.length := by
  induction gs generalizing j with
  | nil => simp [rowsFrom]
  | cons g gs ih => simp [rowsFrom,gateRows,ih,Nat.mul_add,Nat.add_comm]; omega

theorem rowsFrom_fields (w m j : Nat) (gs : List Gate) :
    (rowsFrom w m j gs).flatMap rowFields = gateFieldStream w m j gs := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih => simp [rowsFrom,gateFieldStream,List.flatMap_append,gateFields,ih]

theorem canonical_fields_numeric (s : SAT3) : canonicalSATFields s =
    natField s.n :: natField (numericRows s).length :: (numericRows s).flatMap rowFields := by
  simp [canonicalSATFields,fieldList,numericRows,rowFields,literalRawFields,List.flatMap_map]; rfl

private theorem rename_value {w n : Nat} (h : DefinitionalCNF.Literal (Wire (Fin w) n)) :
    ((renameLiteral h).index.val,(renameLiteral h).sign) = (wire 0 h.1,h.2) := by
  rcases h with ⟨i,b⟩
  cases i <;> rfl

theorem satInstance_numeric {w : Nat} (c : Circuit (Fin w)) :
    numericRows (satInstance c) = project 0 (formula c) := by
  simp [numericRows,satInstance,project,List.map_map,Function.comp_def,rename_value]

theorem formula_numeric (w W : Nat) (gs : List Gate) (port : Fin W) :
    numericRows (satInstance (selectCircuit w W gs port)) =
      [[(w+gs.length,false)]] ++ rowsFrom w gs.length 0 gs ++ [outputRow w gs.length (W-1-port.val)] := by
  rw [satInstance_numeric]
  let p := compile (initial w) gs
  change project 0 (base p.table ++ [[(p.address (W-1-port.val),true)]]) = _
  have A := base_all (initial w) gs (j:=0) (by simp : 0+gs.length=gs.length) (initial_matched w _)
  simp only [Nat.sub_zero,initial_rows] at A
  have adr := finalAddress (initial w) gs (j:=0) (by simp : 0+gs.length=gs.length)
    (initial_matched w _) (W-1-port.val)
  simp only [Nat.sub_self] at adr
  change wire 0 (p.address (W-1-port.val)) = _ at adr
  have dist : project 0 (base p.table++[[(p.address (W-1-port.val),true)]]) =
      project 0 (base p.table) ++ [outputRow w gs.length (W-1-port.val)] := by
    simp [project,outputRow,adr]
  rw [dist]
  exact congrArg (fun l : RawRows => l++[outputRow w gs.length (W-1-port.val)]) A

private theorem pins_numeric {w : Nat} (c : Circuit (Fin w)) (known : Word) (h : known.length≤w) :
    numericRows (pinInputs c known h) = numericRows (satInstance c) ++ pinRows known := by
  simp [numericRows,pinInputs,pinRows,List.map_ofFn]; rfl

/-- Same SAT3 formula as the frozen relative-SSA tableau, through its physical
field encoding, with no order, polarity, pin, row or numbering permutation. -/
theorem pinnedFields_exact (w W : Nat) (gs : List Gate) (port : Fin W) (known : Word)
    (hk : known.length≤w) :
    canonicalSATFields (pinInputs (selectCircuit w W gs port) known hk) =
      pinnedFields w gs (W-1-port.val) known := by
  rw [canonical_fields_numeric,pins_numeric,formula_numeric]
  have nv : (pinInputs (selectCircuit w W gs port) known hk).n = w+gs.length+1 := by
    change w+(selectCircuit w W gs port).gates = _
    rw [selectCircuit_gates]; omega
  rw [nv]
  simp [pinnedFields,List.flatMap_append,rowsFrom_length,rowsFrom_fields,
    show (pinRows known).length = known.length from List.length_ofFn,List.append_assoc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]; apply congrArg natField; omega

/-- The physical verifier construction selects a specific output offset; this
is the endpoint for the raw generator, not an arbitrary satisfiability-equivalent
circuit chosen after serialization. -/
theorem preparedFields_exact (V : Paper7.ReductionLanguages.Verifier) (C d : Nat) (x : Word) :
    let w := (known x).length+width C d x
    let M := V.decider.machine
    let ctrl := V.decider.control
    let clock := verifierClock V
    let port := MultiTape.UniformTableau.Fixed.port M ctrl clock w (.inl V.decider.accept)
    let space := MultiTape.UniformTableau.Fixed.space M ctrl clock w
    fieldsWire (canonicalSATFields (preparedFormula V C d x)) =
      fieldsWire (pinnedFields w (MultiTape.UniformTableau.Fixed.gates M ctrl clock w)
        (space-1-port.val) (known x)) := by
  exact congrArg fieldsWire (pinnedFields_exact _ _ _ _ (known x) (Nat.le_add_right _ _))

#print axioms formula_numeric
#print axioms pinnedFields_exact
#print axioms preparedFields_exact

end WidthPaper.FinalHard.RawTableau.GateFields

