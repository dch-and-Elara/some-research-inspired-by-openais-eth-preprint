import ReadTwoStackRaw
import ReadTwoStackWriteDP
import ReadTwoStackRawFinish
import ReadTwoSmoke

namespace WidthPaper.ReadTwo.StackSmoke

/-- Small executable interpreter of the original action table and stack
operations. The registers are materialized once at each bit step. -/
def evalMachine (m : Machine) : Nat → Fin m.states → Vector Word (m.work+2) → Option Word
  | 0, _, _ => none
  | fuel+1, q, regs =>
    match m.action q (fun j => regs[j.val].head?) with
    | none => some (regs[1])
    | some (next,op) =>
      evalMachine m fuel next (Vector.ofFn (fun j => (op j).apply regs[j.val]))

def evalProgram (fuel : Nat) : Program → Word → Option Word
  | .primitive m, w =>
    evalMachine m fuel m.start (Vector.ofFn (m.initial w).stack)
  | .then p q, w => do
    let u ← evalProgram fuel p w
    evalProgram fuel q u

private theorem evalMachine_of_runs {m : Machine} {f : Frame m} {time : Nat} {w : Word}
    (h : m.Runs f time w) {fuel : Nat} (hb : time ≤ fuel) :
    evalMachine m fuel f.state (Vector.ofFn f.stack) = some w := by
  induction h generalizing fuel with
  | halt h =>
    cases fuel with
    | zero => omega
    | succ fuel => simp only [evalMachine,Vector.getElem_ofFn,h]
  | next h _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [evalMachine,Vector.getElem_ofFn,h]
      exact ih (by omega)

private def run (p : Program) (w : Word) : Option Word := evalProgram 12000 p w
private def finish (target : Bool) (w : Word) : Option Word :=
  run StackFinish.program (StackDP.finishInput target w)

#guard run (.primitive StackNat.machine) (pairWord [true,false] [true,true]) ==
  some (true :: pairWord [true,false] [true,true])
#guard run (.primitive StackNat.machine) [true,true,false,true] == some [false]
#guard run (.primitive StackNat.machine) [true,true] == some [false]
#guard run StackRaw.program (Smoke.triangle 2).word == some (true :: StackBody.encoded (Smoke.triangle 2))
#guard run StackRaw.program (Smoke.sparse 1).word == some (true :: StackBody.encoded (Smoke.sparse 1))
#guard run StackRaw.program (Smoke.emptyClause 0 0).word ==
  some (true :: StackBody.encoded (Smoke.emptyClause 0 0))
#guard run StackRaw.program ((Smoke.triangle 2).word.dropLast) == some [false]
#guard run StackRaw.program [] == some [false]

-- Diagnostic: lexical decoding recognizes the body even when the header's
-- clause count disagrees. The decision-language validation rejects it.
private def wrongCount : Word :=
  natWord 1 ++ natWord 1 ++ natWord 0 ++ StackBody.original (Smoke.emptyClause 1 1)

#guard run StackRaw.program wrongCount == some (true :: StackBody.encoded (Smoke.emptyClause 1 1))
#guard !(wordDecision false wrongCount)

private def key₀ := StackKey.word (executableKey false false)
private def key₁ := StackKey.word (executableKey true true)
private def old : List (Word × Word) := [(key₀,[false]),(key₁,[true,false])]
#guard run StackLookup.program (StackLookup.inputWord key₀ ((key₀,[])::old)) == some [true]
#guard run StackWrite.writeThenLookup (StackWrite.queryInput key₀ [true] key₀ old) == some [true,true]
#guard run StackWrite.writeThenLookup (StackWrite.queryInput key₀ [true] key₁ old) == some [true,true,false]

#guard finish true (Smoke.repeated false).word == some [true]
#guard finish false (Smoke.repeated false).word == some [false]
#guard finish false (Smoke.repeated true).word == some [true]
#guard finish false (Smoke.sparse 1).word == some [true]
#guard finish false (Smoke.sparse 0).word == some [false]
#guard finish true Smoke.readThree.word == some [false]
#guard finish true ((Smoke.triangle 2).word ++ [false]) == some [false]

#guard run StackWriteDP.program (StackWriteDP.stagedRaw true (Smoke.repeated false).word) == some [true]
#guard run StackWriteDP.program (StackWriteDP.stagedRaw false (Smoke.repeated false).word) == some [false]
#guard run StackWriteDP.program (StackWriteDP.stagedRaw false (Smoke.sparse 1).word) == some [true]
#guard run StackWriteDP.program (StackWriteDP.stagedRaw true ((Smoke.triangle 2).word ++ [false])) ==
  some [false]

#eval "PASS 24 physical stack interpreter checks (frontier preparation supplied separately)"

#print axioms evalMachine_of_runs

end WidthPaper.ReadTwo.StackSmoke

