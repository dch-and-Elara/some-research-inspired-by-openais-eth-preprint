import GateFramingHeader
namespace WidthPaper.FinalHard.RawTableau.Framing
open Paper7.WordSimulation WidthPaper.Emitter WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.Normalize WidthPaper.ReadTwo WidthPaper.ReductionComplete.StackWire
open RawTableau.CounterStack RawTableau.PhysicalFields RawTableau.GateFields
set_option autoImplicit false

/-- Prefix starts from genuine w,m and the prefix bits; no formula header,
variable count, clause count, or false-wire address is supplied. -/
def pre : Block K := (liftBlock (firstBanks 12 FinalHard.unaryField.work) (payAll headerScript)).seq
  ((emitAll 8 hargs).seq (liftBlock (firstBanks 12 FinalHard.unaryField.work) (clearSlots [9,10,11])))

def headClock (N : Nat) :=
  12*(10*N+3)+1 + (5*unitCost (4*(N+1)+2)+1) + (3*(6*N+3)+4)

theorem pre_runs (s : Store 12) (w m : Nat) (xs : Word) (h : Ready s w m xs)
    (ha : s 9=[]) (hb : s 10=[]) (hc : s 11=[]) :
    ∃ t≤headClock (w+m+xs.length),
      pre.Run (twoStores s PhysicalFields.blank) t
        (twoStores (put s 8 ((fieldsWire (headerFields w m xs.length)).reverse++s 8)) PhysicalFields.blank) := by
  obtain ⟨t,ht,r⟩ := payAll_runs s w m xs headerScript h
  rw [header_built s w m xs.length ha hb hc] at r
  change t≤12*(10*(w+m+xs.length)+3)+1 at ht
  have first := lift_first_run PhysicalFields.blank r
  obtain ⟨u,hu,p⟩ := h_emit s w m xs.length
  let out := (fieldsWire (headerFields w m xs.length)).reverse++s 8
  let mid := put (headerState s w m xs.length) 8 out
  obtain ⟨v,hv,q⟩ := clearSlots_runs [9,10,11] mid
  have eq : clearState mid [9,10,11] = put s 8 out := by
    funext i
    by_cases a : i=9 <;> by_cases b : i=10 <;> by_cases c : i=11 <;>
      simp_all [clearState,mid,headerState,put]
  rw [eq] at q
  have length : v≤3*((w+m+1)+(4*m+2+xs.length)+(w+m))+4 := by
    simpa [mid,headerState,put,Nat.add_assoc] using hv
  have run := seq_run first (seq_run p (lift_first_run PhysicalFields.blank q))
  exact ⟨_,by unfold headClock;unfold hcap at hu;omega,run⟩

/-- The output assertion uses the computed absolute index at bank 9.
The pins then consume the raw known word in forward order. All non-output banks
except the known stream (12) and pin index (13) are restored untouched. -/
def post : Block K := (emitAll 8 (unitRow (9 : Bank 12) true)).seq pins
def trailerFields (outId : Nat) (xs : Word) : List Field :=
  oneFields outId true ++ (pinRows xs).flatMap rowFields

theorem post_runs (s : Store 12) (outId : Nat) (xs : Word)
    (addrBank : s 9=marks outId) (bits : s 12=xs) (zero : s 13=[]) :
    ∃ t≤unitCost outId + (xs.length*(unitCost xs.length+6)+1),
      post.Run (twoStores s PhysicalFields.blank) t
        (twoStores (pinStore s [] ((fieldsWire (trailerFields outId xs)).reverse++s 8) xs.length)
          PhysicalFields.blank) := by
  obtain ⟨t,ht,r⟩ := unit_runs 8 (9 : Bank 12) s outId true (by decide) addrBank
  let o := (fieldsWire (oneFields outId true)).reverse++s 8
  obtain ⟨u,hu,p⟩ := pins_runs s xs o 0
  have eq : pinStore s xs o 0=put s 8 o := by simp [pinStore,←bits,←zero]
  rw [eq,Nat.zero_add,pinsFrom_zero] at p
  simp only [Nat.zero_add] at hu
  have rr := seq_run r p
  exact ⟨t+u,by omega,by simpa [post,o,trailerFields,fieldsWire,List.reverse_append,List.append_assoc] using rr⟩

/-- Exact join of the prefix, per-gate packets and trailer in their frozen order. -/
theorem framed_fields (w : Nat) (gs : List MultiTape.RelativeSSA.Gate) (outOffset : Nat) (xs : Word) :
    headerFields w gs.length xs.length ++ gateFieldStream w gs.length 0 gs ++
      trailerFields (addr w gs.length gs.length outOffset) xs =
    pinnedFields w gs outOffset xs := by
  simp [pinnedFields,headerFields,oneFields,rowFields,literalRawFields,outputRow,trailerFields,List.append_assoc]

#print axioms pre_runs
#print axioms post_runs
end WidthPaper.FinalHard.RawTableau.Framing
