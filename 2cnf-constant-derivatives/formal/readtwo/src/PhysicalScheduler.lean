import StackBlocks
import BodyRaw
import HostPluck
import OccurrenceBank
import FinalInterface

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
set_option autoImplicit false

-- The body parser uses input through records in its frozen port order.
def src : R := 0
def output : R := 1
def varCount : R := 6
def budget : R := 7
def records : R := 10
def anchor : R := 11
def tip : R := 12
def side : R := 13
def leftId : R := 14
def rightId : R := 15
def leftSign : R := 16
def rightSign : R := 17
def leftAnchor : R := 18
def leftTip : R := 19
def rightAnchor : R := 20
def rightTip : R := 21
def saved : R := 22
def selected : R := 23
def query : R := 24
def tmp : R := 25
def tmpB : R := 26
def tokens : R := 27
def scratch : R := 28
def other : R := 29
def events : R := 30
def ok : R := 31
def fresh : R := 32
def unusedVar : R := 33

def bodyPorts : Fin 10 → R := ![src,2,3,4,5,varCount,budget,8,9,records]
def occurrencePorts : Fin 5 → R := ![query,tokens,tmp,tmpB,scratch]
def hostPorts : Fin 6 → R := ![src,query,tmp,tmpB,saved,tokens]
def cutPorts : Fin 6 → R := ![src,query,tokens,tmp,saved,selected]

def readField (fromId into : R) : Code :=
  loop (one fromId) (pop fromId ++ moveTop fromId tmp) ++ pop fromId ++ reverseOnto tmp into

def readLiteral (id sign : R) : Code :=
  branch (one selected) (pop selected ++ moveTop selected sign ++ readField selected id) []

/-- Preserve the pending clauses while deriving the occurrence wire. -/
def prepareKeys : Code :=
  duplicate src tmp saved ++ loop (occupied saved)
    (branch (one saved)
      (pop saved ++ pop saved ++
       loop (one saved) (fixed [(saved,.pop),(other,.push true)] ++ moveTop saved other) ++
       fixed [(saved,.pop),(other,.push false)])
      (pop saved)) ++ reverseOnto other query

def decrement : Code :=
  loop (fun t => t varCount == some false) (fixed [(varCount,.pop),(tmp,.push true)]) ++
  pop varCount ++ push varCount false ++ reverseOnto tmp varCount

def unusedCheck : Code :=
  pop tokens ++ loop (occupied tokens) (pop tokens ++ decrement) ++
  loop (fun t => t varCount == some false) (pop varCount) ++
  atom (fun t => writes [(unusedVar,.push ((t varCount).isSome))])

def equalKeys (a b flag : R) : Code :=
  duplicate a tmp query ++ duplicate b tmp other ++
  loop (fun t => (t query).isSome && t query == t other)
    (fixed [(query,.pop),(other,.pop)]) ++
  atom (fun t => writes [(flag,.push ((t query).isNone && (t other).isNone))]) ++
  erase query ++ erase other

def makeQuery (id : R) : Code :=
  duplicate id tmp other ++ loop (occupied other)
    (push query true ++ moveTop other query) ++ push query false

def takeHost : Code :=
  branch (occupied anchor)
    (branch (occupied tip) (makeQuery tip) (makeQuery anchor) ++
     invoke HostMachine.machine hostPorts ++ move saved tmp src ++ move tmpB tmp selected)
    (push tokens false ++ invoke StableCut.machine cutPorts)

def emitSmall (n : Nat) : Code := List.replicate n (fun pc _ => (pc+1,writes [(events,.push true)])) ++ push events false

def emitBySide (off : Nat) : Code :=
  branch (one side) (emitSmall (off+2)) (emitSmall (off+1))

def freshSlot (t : Top) : Nat :=
  if (t tip).isSome && t side != some true then 2 else 1

def rowHit (row : Nat) (sg a v : R) (t : Top) : Bool :=
  let slot := if t a == some true then 0 else if t v == some true then
    (if t side == some true then 2 else 1) else freshSlot t
  t sg == some (row.testBit slot)

/-- Compute each truth-table bit directly from the two signed literals and
their physical comparison flags. The eight constant weights write the
unary clause code onto the same accumulator as introduce/forget. -/
def emitTable : Code :=
  (List.range 8).flatMap (fun row =>
    branch (fun t => rowHit row leftSign leftAnchor leftTip t ||
      rowHit row rightSign rightAnchor rightTip t)
      (List.replicate (2^row) (fun pc _ => (pc+1,writes [(events,.push true)]))) []) ++
  emitSmall 6

def freshLit (sign a v : R) : Test := fun t =>
  (t sign).isSome && t a != some true && t v != some true

def classify (id sign a v : R) : Code :=
  branch (occupied sign) (equalKeys id anchor a ++ equalKeys id tip v) []

def processClause : Code :=
  readLiteral leftId leftSign ++ readLiteral rightId rightSign ++ pop selected ++
  branch (fun t => (t anchor).isNone && (t leftSign).isSome)
    (duplicate leftId tmp anchor ++ emitSmall 0) [] ++
  classify leftId leftSign leftAnchor leftTip ++ classify rightId rightSign rightAnchor rightTip ++
  branch (freshLit leftSign leftAnchor leftTip) (duplicate leftId tmp fresh)
    (branch (freshLit rightSign rightAnchor rightTip) (duplicate rightId tmp fresh) []) ++
  branch (occupied fresh) (branch (fun t => freshSlot t == 2) (emitSmall 2) (emitSmall 1)) [] ++
  emitTable ++ branch (occupied tip) (emitBySide 3) [] ++
  branch (occupied fresh)
    (atom (fun t => writes [(other,.push (freshSlot t == 2))]) ++ erase side ++ moveTop other side) (erase side) ++
  erase tip ++ move fresh tmp tip ++
  ([leftId,rightId,leftSign,rightSign,leftAnchor,leftTip,rightAnchor,rightTip].flatMap erase)

def miss : Code :=
  branch (occupied tip) (emitBySide 3 ++ erase tip ++ erase side) (emitSmall 3 ++ erase anchor)

def scheduleAll : Code :=
  loop (fun t => (t src).isSome || (t anchor).isSome)
    (takeHost ++ branch (occupied selected) processClause miss)

/-- Assemble the budget prefix after the physical schedule. The budget is
already little-endian at the body exit, so no scan over its numeric value
is needed. -/
def finishWire : Code :=
  reverseOnto events output ++ push output false ++
  loop (occupied budget) (moveTop budget output ++ push output true)

def constantWire (bits : Word) : Code :=
  bits.reverse.flatMap (push output)

def onValid (target : Bool) : Code :=
  reverseOnto records src ++ prepareKeys ++ invoke OccurrenceBank.machine occurrencePorts ++
  branch (one tokens)
    (unusedCheck ++ duplicate budget tmp other ++
     loop (fun t => t other == some false) (pop other) ++
     branch (fun t => !target && t unusedVar == some true && (t other).isSome)
       (constantWire (Budget.input (StackHeader.payload 1) [eventNumber (.forget 0)]))
       (erase other ++ scheduleAll ++ finishWire))
    (constantWire (Budget.input (StackHeader.payload 0) []))

def code (target : Bool) : Code :=
  invoke BodyMachine.machine bodyPorts (fun q => writes [(ok,.push (q == BodyMachine.accept))]) ++
  branch (one ok) (onValid target) (constantWire (Budget.input (StackHeader.payload 0) []))

def front (target : Bool) : Program := .primitive (runMachine (code target))
noncomputable def solver (target : Bool) : Program := .then (front target) (solveEventWord target)

end WidthPaper.ReadTwo.Complete.PhysicalScheduler
