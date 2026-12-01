import Lean
import Lean.Util.PtrSet
open Lean

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Enumerate exactly the named references in a kernel expression, including
the structure name stored in a projection. The pointer set only avoids
revisiting shared expression nodes. Nothing is evaluated or elaborated. -/
unsafe def referenceNames (root : Expr) : Array Name := Id.run do
  let mut pending := #[root]
  let mut seen : PtrSet Expr := mkPtrSet
  let mut names : NameHashSet := {}
  while !pending.isEmpty do
    let e := pending.back!
    pending := pending.pop
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .forallE _ d b _ | .lam _ d b _ => pending := (pending.push d).push b
    | .letE _ t v b _ => pending := ((pending.push t).push v).push b
    | .app f a => pending := (pending.push f).push a
    | .mdata _ b => pending := pending.push b
    | .proj n _ b => names := names.insert n; pending := pending.push b
    | .const n _ => names := names.insert n
    | _ => pure ()
  return names.toArray

def declarationKind : ConstantInfo → String
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "definition"
  | .thmInfo _    => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"

def metadataNames : ConstantInfo → List Name
  | .inductInfo v => v.ctors
  | .ctorInfo v   => [v.induct]
  | .recInfo v    => v.all ++ v.rules.map (·.ctor)
  | _             => []

unsafe def bodyNames (c : ConstantInfo) : Array Name := Id.run do
  if let some value := c.value? (allowOpaque := true) then
    return referenceNames value
  if let .recInfo v := c then
    return v.rules.foldl (fun a r => a ++ referenceNames r.rhs) #[]
  return #[]

def emit (out : IO.FS.Stream) (fields : List String) : IO Unit := do
  for f in fields do
    if f.contains '\t' || f.contains '\n' || f.contains '\r' then
      throw <| IO.userError "tab or newline in an audit field"
  out.putStrLn ("\t".intercalate fields)

def moduleName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str Name.anonymous

def boolFlag (b : Bool) : String := if b then "1" else "0"

unsafe def scanModules (input : System.FilePath) : IO Unit := do
  let out ← IO.getStdout
  let input ← IO.FS.readFile input
  let mut todo := #[]
  for l in input.splitOn "\n" do
    if l.isEmpty then continue
    let mod := moduleName l
    unless mod.toString == l do throw <| IO.userError ("noncanonical module name: " ++ l)
    todo := todo.push mod
  if todo.isEmpty then throw <| IO.userError "no root modules specified"
  let mut seen : NameHashSet := {}
  let mut next := 0
  while next < todo.size do
    let mod := todo[next]!
    next := next + 1
    if seen.contains mod then continue
    seen := seen.insert mod
    let base ← findOLean mod
    let server := OLeanLevel.server.adjustFileName base
    let priv := OLeanLevel.private.adjustFileName base
    let parts ←
      if (← priv.pathExists) then
        unless (← server.pathExists) do throw <| IO.userError s!"{mod}: missing server part of private olean"
        pure #[base, server, priv]
      else pure #[base]
    let data ← readModuleDataParts parts
    let some (front, _) := data[0]? | throw <| IO.userError s!"{mod}: no exported olean data"
    unless front.isModule == (parts.size == 3) do
      throw <| IO.userError s!"{mod}: expected full .olean.private data for module-style files"
    let some (full, _) := data[data.size - 1]? | throw <| IO.userError s!"{mod}: no full olean data"
    unless full.isModule == front.isModule && full.imports == front.imports do
      throw <| IO.userError s!"{mod}: inconsistent full/exported headers"
    emit out (["M", mod.toString, boolFlag full.isModule, toString full.constants.size] ++ parts.toList.map (·.toString))
    for i in full.imports do
      emit out ["I", i.module.toString, boolFlag i.isExported, boolFlag i.importAll, boolFlag i.isMeta]
      unless seen.contains i.module do todo := todo.push i.module
    unless full.constNames.size == full.constants.size do
      throw <| IO.userError s!"{mod}: inconsistent number of constant names"
    for name in full.constNames, c in full.constants do
      unless name == c.name do
        throw <| IO.userError s!"{mod}: inconsistent stored name {name} vs {c.name}"
      let tys := referenceNames c.type
      let vals := bodyNames c
      let aux := metadataNames c
      emit out (["C", c.name.toString, declarationKind c, toString tys.size, toString vals.size, toString aux.length]
        ++ tys.toList.map (·.toString) ++ vals.toList.map (·.toString) ++ aux.map (·.toString))
    emit out ["E"]
  emit out ["DONE", toString seen.size]

unsafe def main (args : List String) : IO Unit := do
  let [input] := args | throw <| IO.userError "usage: lean --run StoredAudit.lean ROOT_MODULES_TXT"
  scanModules (System.FilePath.mk input)

