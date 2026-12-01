import ReadTwoEndpoint
import ReadTwoBags

namespace WidthPaper.ReadTwo.Smoke

def triangle (k : Nat) : Raw2CNF :=
  ⟨3, [[⟨0,true⟩,⟨1,true⟩], [⟨1,true⟩,⟨2,true⟩], [⟨2,true⟩,⟨0,true⟩]], k,
    by decide⟩

def centreFirstPath (k : Nat) : Raw2CNF :=
  ⟨3, [[⟨1,true⟩,⟨0,true⟩], [⟨1,true⟩,⟨2,true⟩]], k, by decide⟩

def repeated (negative : Bool) : Raw2CNF :=
  ⟨1, [[⟨0,true⟩,⟨0,!negative⟩]], 1, by revert negative; decide⟩

def emptyClause (n k : Nat) : Raw2CNF :=
  ⟨n, [[]], k, by simp⟩

def sparse (k : Nat) : Raw2CNF :=
  ⟨2^60, [[⟨0,true⟩]], k, by decide⟩

def readThree : Raw2CNF :=
  ⟨1, [[⟨0,true⟩],[⟨0,true⟩],[⟨0,true⟩]], 1, by decide⟩

#guard (rawBags (triangle 2)).any (fun b => b.card == 3)
#guard !(wordDecision false (triangle 2).word)
#guard wordDecision true (triangle 2).word
#guard wordDecision false (triangle 3).word
#guard !(wordDecision true (triangle 1).word)
#guard wordDecision true (repeated false).word
#guard wordDecision false (repeated true).word
#guard !(wordDecision true (repeated true).word)
#guard wordDecision false (emptyClause 1 1).word
#guard !(wordDecision false (emptyClause 0 1).word)
#guard !(wordDecision true (emptyClause 1 1).word)
#guard wordDecision true (sparse 1).word
#guard wordDecision false (sparse 1).word
#guard !(wordDecision false (sparse 0).word)
#guard !(wordDecision true readThree.word)
#guard !(wordDecision true ((triangle 2).word ++ [false]))
#guard !(wordDecision false [])
#guard !(wordDecision true (centreFirstPath 2).word)
#guard wordDecision true (centreFirstPath 3).word
#guard !(wordDecision true ([true,true,true,false,false,true,true] ++ (triangle 2).word.drop 5))

#eval "PASS 20 read-two executable regression checks"

end WidthPaper.ReadTwo.Smoke

