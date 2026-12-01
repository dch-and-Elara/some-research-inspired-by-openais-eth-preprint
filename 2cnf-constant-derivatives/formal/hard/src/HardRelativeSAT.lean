import Paper7SATBridge
import Paper7.WordMultiTapeRelativeCircuit

namespace WidthPaper.VII.RelativeFile

open Paper7 Paper7.CircuitEncoding Paper7.WordSimulation
open Paper7.WordSimulation.MultiTape.RelativeSSA

/-- The newest-first addresses used by the actual VII relative gate file.
The zero gate is stored once and supplies every absent input. -/
structure Prefix (w : Nat) where
  gates : Nat
  table : SharedCircuit.Program (Op (Fin w)) gates
  address : Nat → Wire (Fin w) gates

def initial (w : Nat) : Prefix w :=
  ⟨1,.push .empty (.constant false),
    fun i => if h : i < w then .inl ⟨w-1-i,by omega⟩ else .inr 0⟩

def emitGate {w : Nat} (p : Prefix w) (g : Gate) : Prefix w :=
  ⟨p.gates+1,
    .push p.table (.binary (MultiTape.Interpreter.truth g.lut) (p.address g.x) (p.address g.y)),
    fun i => match i with
      | 0 => .inr 0
      | i+1 => lift (p.address i)⟩

def Prefix.read {w : Nat} (p : Prefix w) (a : Fin w → Bool) : Nat → Bool :=
  env p.table a ∘ p.address

theorem initial_read (w : Nat) (a : Fin w → Bool) :
    (initial w).read a = (inputs w).run a := by
  funext j
  by_cases h : j < w <;> simp [initial,Prefix.read,inputs,env,Block.run,Block.retain,Block.project,h,
    Op.value,Op.apply,SharedCircuit.Program.run]

theorem emit_read {w : Nat} (p : Prefix w) (g : Gate) (a : Fin w → Bool) :
    (emitGate p g).read a = (node g).run (p.read a) := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    change env _ a (lift (p.address j)) = env p.table a (p.address j)
    cases p.address j <;> rfl

def compile {w : Nat} (p : Prefix w) (gs : List Gate) : Prefix w :=
  gs.foldl emitGate p

theorem compile_read {w : Nat} (p : Prefix w) (gs : List Gate) (a : Fin w → Bool) :
    (compile p gs).read a = (chain gs).run (p.read a) := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih =>
    change (compile (emitGate p g) gs).read a = (chain gs).run ((node g).run (p.read a))
    rw [ih,emit_read]

theorem compile_gates {w : Nat} (p : Prefix w) (gs : List Gate) :
    (compile p gs).gates = p.gates + gs.length := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih =>
    change (compile (emitGate p g) gs).gates = p.gates + (gs.length+1)
    rw [ih]
    simp [emitGate,Nat.add_right_comm,Nat.add_assoc]

def selectCircuit (w W : Nat) (gs : List Gate) (port : Fin W) : Circuit (Fin w) :=
  let p := compile (initial w) gs
  ⟨p.gates,p.table,p.address (W-1-port.val)⟩

theorem selectCircuit_eval (w W : Nat) (gs : List Gate) (port : Fin W) (a : Fin w → Bool) :
    (selectCircuit w W gs port).eval a =
      ((inputs w).seq (chain gs)).run a (W-1-port.val) := by
  change (compile (initial w) gs).read a (W-1-port.val) = _
  rw [compile_read,initial_read]
  rfl

theorem selectCircuit_gates (w W : Nat) (gs : List Gate) (port : Fin W) :
    (selectCircuit w W gs port).gates = 1 + gs.length :=
  compile_gates (initial w) gs

theorem read_file_sat_iff (w W : Nat) (gs : List Gate) (port : Fin W) :
    SAT3Language (satInstance (selectCircuit w W gs port)).word ↔
      ∃ a : Fin w → Bool, ((inputs w).seq (chain gs)).run a (W-1-port.val) = true := by
  rw [sat_word_iff]
  simp only [selectCircuit_eval]

end WidthPaper.VII.RelativeFile

#print axioms WidthPaper.VII.RelativeFile.read_file_sat_iff
#print axioms WidthPaper.VII.RelativeFile.selectCircuit_gates
