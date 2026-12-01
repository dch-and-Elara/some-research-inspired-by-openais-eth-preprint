import ScheduleInvocation

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

def scheduleWire {I : Type} (number : I → Nat) (inputs : Nat) (old : Table I) : Word :=
  (gateStream (old.map (Emitter.numberGate (Emitter.registerNumber number inputs)))).reverse

def saveScheduleResult (s : Store 18) (dst : Bank 18) (wire : Word) (next result : Nat) : Store 18 :=
  put (put (put s 6 (marks next)) 7 wire) dst (marks result)

private abbrev gb := firstBanks 12 26

private def gateIns (a b : Bank 18) (ha : a ≠ 19) (hb : b ≠ 19) : List (BankRoute scheduleScratch) :=
  [send 6 (gb 5) (by decide), send 7 (gb 8) (by decide), send a (gb 3) ha, send b (gb 4) hb]

private def gateOuts (dst : Bank 18) (hd : dst ≠ 19) : List (BankRoute scheduleScratch) :=
  [receive (gb 5) 6 (by decide), receive (gb 8) 7 (by decide), receive (gb 2) dst hd]

def scheduleGate (op : GateOpcode) (a b dst : Bank 18)
    (ha : a ≠ 19 := by decide) (hb : b ≠ 19 := by decide) (hd : dst ≠ 19 := by decide) : Block 60 :=
  invokeSchedule (gateIns a b ha hb) (gateOuts dst hd) (liftBlock gb (appendGateAndCapture op))

theorem scheduleCallTime_mono (ni no : Nat) {M N T U : Nat} (hm : M ≤ N) (ht : T ≤ U) :
    scheduleCallTime ni no M T ≤ scheduleCallTime ni no N U := by
  unfold scheduleCallTime
  gcongr

theorem scheduleGate_runs (op : GateOpcode) (a b dst : Bank 18)
    (ha : a ≠ 19) (hb : b ≠ 19) (hd : dst ≠ 19)
    (s : Store 18) (A B fresh M : Nat) (wire : Word)
    (first : s a = marks A) (second : s b = marks B)
    (next : s 6 = marks fresh) (stream : s 7 = wire)
    (scratch : s 19 = []) (fit : boundedStore s M) :
    ∃ t ≤ scheduleCallTime 4 3 M (22*M+20),
      (scheduleGate op a b dst ha hb hd).Run (scheduleFrame s) t
        (scheduleFrame (saveScheduleResult s dst
          ((numberedGateWord (applyOpcode op A B)).reverse++wire) (fresh+1) fresh)) := by
  let empty : Store 12 := fun _ => []
  let park : Store 26 := fun _ => []
  let input := put (put (put (put empty 5 (marks fresh)) 8 wire) 3 (marks A)) 4 (marks B)
  have init : routeStore (gateIns a b ha hb) (scheduleFrame s) = twoStores s (twoStores input park) := by
    have frame : (fun _ : Bank 40 => ([] : Word)) = twoStores empty park := by
      funext j
      unfold twoStores
      split <;> rfl
    simp only [gateIns,routeStore,List.foldl_cons,List.foldl_nil,scheduleFrame,frame,send,
      twoStores_left,twoStores_put_next,twoStores_put_first,next,stream,first,second,input]
  obtain ⟨u,hu,physical⟩ := appendGateAndCapture_runs op input A B fresh
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  let w := (numberedGateWord (applyOpcode op A B)).reverse++wire
  let output := put (put (put input 2 (marks fresh)) 8 w) 5 (marks (fresh+1))
  have core : (appendGateAndCapture op).Run input u output := by
    exact physical
  have harvest :
      routeStore (gateOuts dst hd) (twoStores s (twoStores output park)) =
        twoStores (saveScheduleResult s dst w (fresh+1) fresh) (twoStores output park) := by
    have w' : output 8 = w := rfl
    have r' : output 2 = marks fresh := rfl
    have n' : output 5 = marks (fresh+1) := put_here ..
    simp only [gateOuts,routeStore,List.foldl_cons,List.foldl_nil,receive,
      twoStores_right,twoStores_left,twoStores_put_first,n',w',r',saveScheduleResult]
  obtain ⟨t,ht,run⟩ := invokeSchedule_runs _ _ scratch fit init (lift_first_run park core) harvest
  have fa := fit a
  have fb := fit b
  have ff := fit 6
  rw [first,marks_len] at fa
  rw [second,marks_len] at fb
  rw [next,marks_len] at ff
  have hlim : u ≤ 22*M+20 := by
    change u ≤ 3*([ ] : Word).length+6*fresh+8*(A+B)+20 at hu
    simp only [List.length_nil] at hu
    omega
  exact ⟨t,ht.trans (scheduleCallTime_mono 4 3 le_rfl hlim),run⟩

theorem scheduleWire_append {I : Type} (number : I → Nat) (inputs : Nat)
    (old : Table I) (g : Gate (Register I)) :
    scheduleWire number inputs (old++[g]) =
      (numberedGateWord (Emitter.numberGate (Emitter.registerNumber number inputs) g)).reverse++
        scheduleWire number inputs old := by
  simp only [scheduleWire,List.map_append,gateStream,List.flatMap_append,List.reverse_append,
    List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]

#print axioms scheduleGate_runs

end WidthPaper.ReductionComplete.Normalize
