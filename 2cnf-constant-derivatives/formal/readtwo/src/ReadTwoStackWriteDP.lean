import ReadTwoStackRawFinish
import ReadTwoStackWrite

namespace WidthPaper.ReadTwo.StackWriteDP

private def routeRecords (query : Word) : List (Word × Word) → Word × Word
  | [] => ([],query)
  | new :: rest => (rest.flatMap StackLookup.record,query ++ StackLookup.record new)

private theorem routeRecords_append (query : Word) (xs : List (Word × Word)) :
    (routeRecords query xs).2 ++ (routeRecords query xs).1 =
      query ++ xs.flatMap StackLookup.record := by
  cases xs <;> simp [routeRecords,List.append_assoc]

private def route (es : List Event) (target : Bool) (budget : Nat) : Word × Word :=
  routeRecords (StackLookup.field (StackKey.word (executableKey target true)))
    ((StackDP.rows es).map
      (fun (key,price) => (StackKey.word key,StackDP.valueWord es.length budget price)))

private theorem route_append (es : List Event) (target : Bool) (budget : Nat) :
    (route es target budget).2 ++ (route es target budget).1 = StackDP.framed es target budget :=
  routeRecords_append _ _

/-- The current output record and saved table are separate fields. The
primitive write puts the new record first before the physical lookup. -/
def staged (es : List Event) (target : Bool) (budget : Nat) : Word :=
  let p := route es target budget
  StackLookup.field p.1 ++ p.2

def program : Program := .then StackWrite.program StackFinish.program

theorem program_runs (es : List Event) (target : Bool) (budget : Nat) :
    ∃ t ≤ (3600*(frontierLimit+1)+106)*(es.length+2),
      program.Runs (staged es target budget) t [executableAccept es target budget] := by
  let p := route es target budget
  have hw := StackWrite.program_runs p.1 p.2
  change StackWrite.program.Runs (staged es target budget) _ (p.2 ++ p.1) at hw
  rw [route_append es target budget] at hw
  obtain ⟨t,ht,hf⟩ := StackDP.program_runs es target budget
  refine ⟨(3*p.1.length+2*p.2.length+5)+1+t,?_, .then hw hf⟩
  have hlen := StackDP.framed_length es target budget
  rw [← route_append es target budget,List.length_append] at hlen
  change p.2.length+p.1.length ≤ _ at hlen
  have hwrite : 3*p.1.length+2*p.2.length+5+1 ≤
      3*(520*(frontierLimit+1)*(es.length+2))+6 := by omega
  calc
    _ ≤ 3*(520*(frontierLimit+1)*(es.length+2))+6+
      (2000*(frontierLimit+1)+100)*(es.length+2) := Nat.add_le_add hwrite ht
    _ ≤ _ := by
      have h : (3*520)*(frontierLimit+1)*(es.length+2) ≤
          1600*(frontierLimit+1)*(es.length+2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have hx : 6 ≤ 6*(es.length+2) := by omega
      calc
        _ = (3*520)*(frontierLimit+1)*(es.length+2)+6+
            (2000*(frontierLimit+1)+100)*(es.length+2) := by ring
        _ ≤ 1600*(frontierLimit+1)*(es.length+2)+6*(es.length+2)+
            (2000*(frontierLimit+1)+100)*(es.length+2) :=
              Nat.add_le_add_right (Nat.add_le_add h hx) _
        _ = _ := by ring

def stagedRaw (target : Bool) (w : Word) : Word :=
  let p := StackDP.prepareRaw target w
  staged p.1 target p.2

/-- Both derivative targets, on the prepared input to the combined record
write, lookup and compare program. -/
theorem stagedRaw_runs (target : Bool) (w : Word) :
    ∃ b, (b = true ↔ RawReadTwoLanguage (bit target) w) ∧
      ∃ t ≤ (10*(3600*(frontierLimit+1)+106))*(w.length+2),
        program.Runs (stagedRaw target w) t [b] := by
  let p := StackDP.prepareRaw target w
  obtain ⟨t,ht,hr⟩ := program_runs p.1 target p.2
  have hlen : p.1.length ≤ 9*w.length+3 := StackDP.prepareRaw_events target w
  have hcap : p.1.length+2 ≤ 10*(w.length+2) := by omega
  have htime := ht.trans (Nat.mul_le_mul_left (3600*(frontierLimit+1)+106) hcap)
  change program.Runs (stagedRaw target w) t
    [executableAccept (StackDP.prepareRaw target w).1 target (StackDP.prepareRaw target w).2] at hr
  rw [StackDP.prepareRaw_equation] at hr
  refine ⟨wordDecision target w,wordDecision_spec target w, t,?_,hr⟩
  convert htime using 1
  ring

#print axioms program_runs
#print axioms stagedRaw_runs

end WidthPaper.ReadTwo.StackWriteDP

