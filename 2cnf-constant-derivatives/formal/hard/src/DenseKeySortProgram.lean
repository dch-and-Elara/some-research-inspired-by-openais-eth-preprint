import DenseSortedInsert

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

/-- Sort the stream of surviving tagged keys by insertion. Unprocessed
keys are parked on bank 8. The sorted dictionary is on bank 9. Each
insertion scans a length-delimited key stream on bank 0. -/
def sortStep : Block 12 :=
  (readTagAt 8 2 7 (by decide) (by decide) (by decide)).seq
    ((move 7 3).seq ((move 9 7).seq ((move 7 0).seq
      (insertLoaded.seq ((move 0 7).seq (move 7 9))))))

def sortKeysBlock : Block 12 :=
  (move 0 7).seq ((move 7 8).seq
    ((Block.loop (nonempty 8) sortStep).seq ((move 9 7).seq (move 7 1))))

/-- Input and output use the same tagged binary encoding. -/
def sortKeysProgram : Program := .primitive sortKeysBlock.machine

#print axioms sortKeysProgram

end WidthPaper.ReductionComplete.Normalize

