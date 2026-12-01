import ReadTwoStackSmoke

namespace WidthPaper.ReadTwo.Complete.StackBlocks

set_option autoImplicit false

abbrev R := Fin 34
abbrev Bank (α : Type) := R → α
abbrev Top := Bank (Option Bool)
abbrev Ops := Bank StackOp
abbrev Test := Top → Bool
abbrev Instr := Nat → Top → Nat × Ops
abbrev Code := List Instr

def keeps : Ops := fun _ => .keep
def writes (pairs : List (R × StackOp)) : Ops := fun r =>
  ((pairs.find? (fun p => p.1 == r)).map Prod.snd).getD .keep

def atom (f : Top → Ops) : Code := [fun pc top => (pc+1,f top)]
def fixed (ops : List (R × StackOp)) : Code := atom fun _ => writes ops

def branch (p : Test) (yes no : Code) : Code :=
  [fun pc top => (if p top then pc+1 else pc+yes.length+2,keeps)] ++
  yes ++ [fun pc _ => (pc+no.length+1,keeps)] ++ no

def loop (p : Test) (body : Code) : Code :=
  [fun pc top => (if p top then pc+1 else pc+body.length+2,keeps)] ++
  body ++ [fun pc _ => (pc-(body.length+1),keeps)]

def occupied (r : R) : Test := fun t => (t r).isSome
def one (r : R) : Test := fun t => t r == some true
def pop (r : R) := fixed [(r,.pop)]
def push (r : R) (b : Bool) := fixed [(r,.push b)]
def erase (r : R) := loop (occupied r) (pop r)
def moveTop (r s : R) := atom fun t => writes [(r,.pop),(s,.push ((t r).getD false))]
def reverseOnto (r s : R) := loop (occupied r) (moveTop r s)
def move (r tmp dest : R) := reverseOnto r tmp ++ reverseOnto tmp dest
def duplicate (r tmp dest : R) : Code :=
  reverseOnto r tmp ++ loop (occupied tmp) (atom fun t =>
    writes [(tmp,.pop),(r,.push ((t tmp).getD false)),(dest,.push ((t tmp).getD false))])

/-- A block occupies consecutive addresses. Its original halt is a counted
return, optionally setting a caller register from the terminal label. -/
def invoke (m : Machine) (ports : Fin (m.work+2) → R)
    (onExit : Fin m.states → Ops := fun _ => keeps) : Code :=
  let back := Vector.ofFn (n := 34) fun j => (List.finRange (m.work+2)).find? (fun k => ports k == j)
  [fun pc _ => (pc+1+m.start.val,keeps)] ++ (List.finRange m.states).map fun q pc t =>
    match m.action q (fun k => t (ports k)) with
    | none => (pc-q.val+m.states,onExit q)
    | some (s,ops) => (pc-q.val+s.val,fun j => ((back[j.val]).map ops).getD .keep)

def runMachine (c : Code) : Machine :=
  let code := c.toArray
  { work := 32, states := code.size+1, start := ⟨0,by omega⟩
    action := fun q t =>
      if h : q.val < code.size then
        let (pc,ops) := code[q.val] q.val t
        if b : pc ≤ code.size then some (⟨pc,by omega⟩,ops) else none
      else none }

end WidthPaper.ReadTwo.Complete.StackBlocks
