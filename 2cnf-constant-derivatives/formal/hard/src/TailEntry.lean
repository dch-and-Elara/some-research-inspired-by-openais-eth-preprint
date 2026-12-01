import TailFields

namespace WidthPaper.FinalTail

open Emitter

open private WidthPaper.Emitter.addPath WidthPaper.Emitter.addMarkerRow WidthPaper.Emitter.rectangle
  WidthPaper.Emitter.edge WidthPaper.Emitter.positiveOrder from FunctionalEmitter in
private def emitTailSource (base : RawLayout) (inputs n : Nat) (z : Bool) : RawLayout :=
  let publics := (List.range inputs).map (3*·)
  let numHelpers := base.n-inputs
  let pad := if numHelpers%2 == 0 then 3 else if numHelpers == 1 then 2 else 0
  let (_,base) := WidthPaper.Emitter.addPath base pad
  let helpers := (List.range base.n).filter (fun v => v ∉ publics)
  let m := helpers.length
  let (firstPayload,base) := WidthPaper.Emitter.addPath base (if z then 3*n+1 else 1)
  let (markers,first) := WidthPaper.Emitter.addMarkerRow base m
  let rstart := first.n
  let first := WidthPaper.Emitter.rectangle first markers (publics ++ firstPayload)
  let first := (List.range (Nat.clog 2 m)).foldl (fun g bit =>
    [false,true].foldl (fun h b =>
      let l := (markers.zipIdx.filter (fun (_,i) => i.testBit bit == b)).map Prod.fst
      let r := (helpers.zipIdx.filter (fun (_,i) => i.testBit bit != b)).map Prod.fst
      WidthPaper.Emitter.rectangle h l r) g) first
  let r := first.n-rstart
  let k1 := 2*m+n
  let (_,second) := WidthPaper.Emitter.addPath first (if z then 3*k1+1 else 1)
  let outer := second.n
  let final := (List.range r).foldl (fun g i =>
    (List.range outer).foldl (fun h j => if j == rstart+i then h else WidthPaper.Emitter.edge h j (outer+i)) g)
    {second with n := outer+r}
  let global := (List.range r).map (rstart+·) ++ (List.range r).map (outer+·)
  {final with
    bags := final.bags.map (fun b => (b++global).eraseDups.mergeSort (· ≤ ·))
    edges := (final.edges.toList.eraseDups.mergeSort WidthPaper.Emitter.positiveOrder).toArray
    k := k1+2*r}

set_option maxHeartbeats 600000 in
private theorem tailSource_eq (g : RawLayout) (inputs n : Nat) (z : Bool) :
    emitTailSource g inputs n z = emitTail g inputs n z := by
  simp only [emitTailSource,emitTail,publicIds,helperIds,padding,payloadSize,ids,bitRect]

open private WidthPaper.Emitter.finiteGraph WidthPaper.Emitter.RawLayout.ofInstance from FunctionalEmitter in
set_option maxHeartbeats 600000 in
set_option pp.maxSteps 400 in
theorem emitPositive_tail {s : SAT3} {z : Bool} {n : Nat} {net : ScheduledNet}
    (h : positiveInput s z = .nontrivial n net) :
    emitPositive s z =
      (WidthPaper.Emitter.finiteGraph (net.inputs+net.gates.size)
        (FinalEmitter.scheduledRawRows net)).map
          (fun f => emitTail (WidthPaper.Emitter.RawLayout.ofInstance (triangleInstance f 0))
            net.inputs n z) := by
  unfold emitPositive
  rw [h]
  let f := WidthPaper.Emitter.finiteGraph (net.inputs+net.gates.size) (FinalEmitter.scheduledRawRows net)
  change (f.bind fun rows => some (emitTailSource
    (WidthPaper.Emitter.RawLayout.ofInstance (triangleInstance rows 0)) net.inputs n z)) = f.map (fun rows => emitTail
    (WidthPaper.Emitter.RawLayout.ofInstance (triangleInstance rows 0)) net.inputs n z)
  simp only [tailSource_eq]
  cases f <;> rfl

#print axioms emitPositive_tail

end WidthPaper.FinalTail
