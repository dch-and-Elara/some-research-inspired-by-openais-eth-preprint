import ClauseScan
import ReadTwoStackSmoke

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false

def slots (c : NumClause) : Option Word × Option Word :=
  (c.head?.map Prod.snd,(c[1]?).map Prod.snd)

theorem slots_match (key : Word) (c : NumClause) (h : c.length ≤ 2) :
    Scan.rowMatches key (slots c) = containsId key c := by
  obtain _ | ⟨l, _ | ⟨r, _ | ⟨a,t⟩⟩⟩ := c
  · rfl
  · simp [Scan.rowMatches,slots,containsId]
  · simp [Scan.rowMatches,slots,containsId]
  · simp at h

theorem findIdx_slots (key : Word) (cs : List NumClause) (h : ∀ c ∈ cs, c.length ≤ 2) :
    (cs.map slots).findIdx? (Scan.rowMatches key) = cs.findIdx? (containsId key) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.findIdx?_cons,slots_match key c (h c (by simp))]
    rw [ih (fun x hx => h x (by simp [hx]))]

theorem physical_find_pending (key : Word) (cs : List NumClause) (h : ∀ c ∈ cs, c.length ≤ 2) :
    let rows := cs.map slots
    ∃ t ≤ 3*key.length+6*(Scan.rowStream rows).length+8*cs.length+5,
      (Program.primitive Scan.machine).Runs (Scan.setup key rows) t
        (match cs.findIdx? (containsId key) with
          | none => []
          | some j => List.replicate j true++[false]) := by
  obtain ⟨t,ht,hr⟩ := Scan.program_runs key (cs.map slots)
  have matchIdx := findIdx_slots key cs h
  rw [matchIdx] at hr
  refine ⟨t,by simpa only [List.length_map] using ht,?_⟩
  cases e : cs.findIdx? (containsId key) <;> rw [e] at hr <;> simpa [Scan.position] using hr

#print axioms physical_find_pending

private def run (key : Word) (cs : List NumClause) (answer : Word) : Bool :=
  StackSmoke.evalProgram 4000 (.primitive Scan.machine) (Scan.setup key (cs.map slots)) == some answer

#guard run [] [] []
#guard run [] [[(false,[])]] [false]
#guard run [true] [[(true,[false]), (false,[true])],[(true,[true])]] [false]
#guard run [true,false] [[],[(true,[true])],[(true,[true,false])]] [true,true,false]
#guard run [true,false] [[],[(true,[true])],[(true,[true,false,true])]] []
#guard run [true] [[(false,[true,false]),(true,[true])]] [false]
#eval "PASS 6 physical first-host clause scans"

end WidthPaper.ReadTwo.Complete
