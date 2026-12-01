import GateFieldsLUTDispatch
namespace WidthPaper.FinalHard.RawTableau.Framing
open Paper7.WordSimulation WidthPaper.Emitter WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.Normalize WidthPaper.ReadTwo WidthPaper.ReductionComplete.StackWire
open RawTableau.CounterStack RawTableau.PhysicalFields RawTableau.GateFields
set_option autoImplicit false
abbrev K := 12+FinalHard.unaryField.work+2
abbrev mask (i : Bank 12) := firstBanks 12 FinalHard.unaryField.work i
def oneFields (n : Nat) (b : Bool) : List Field := [natField 1,.bit b,natField n]
def unitCost (n : Nat) := 18*n+16*(8*(n+1)^2+2)+40
theorem unitCost_mono {n N : Nat} (h : n≤N) : unitCost n ≤ unitCost N := by
  have p : (n+1)^2 ≤ (N+1)^2 := Nat.pow_le_pow_left (by omega) 2
  unfold unitCost;omega

/-- Fixed-sign single row, reading the unary variable address on the real bank. -/
theorem unit_runs {d : Nat} (dst idx : Bank d) (s : Store d) (n : Nat) (b : Bool)
    (sep : idx≠dst) (hw : s idx=marks n) :
    ∃ t ≤ unitCost n, (emitAll dst (unitRow idx b)).Run (twoStores s PhysicalFields.blank) t
      (twoStores (put s dst ((fieldsWire (oneFields n b)).reverse++s dst)) PhysicalFields.blank) := by
  let f : Bank d → Nat := fun _ => n
  have ok (a : Arg d) (ha : a∈unitRow idx b) : ready dst f s a := by
    simp only [unitRow,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · trivial
    · trivial
    · exact ⟨sep,hw⟩
  obtain ⟨t,ht,run⟩ := emitAll_runs dst f s (unitRow idx b) ok
  have h1 : (natField 1).wire.length≤10 := by decide
  have hb : (Field.bit b).wire.length=2 := rfl
  have hcost : t≤unitCost n := by
    simp only [unitRow,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bound,hb,f] at ht
    unfold unitCost; omega
  exact ⟨t,hcost,run⟩

def pinStore (s : Store 12) (bits out : Word) (j : Nat) : Store 12 :=
  put (put (put s 12 bits) 13 (marks j)) 8 out
@[simp] theorem pin_i (s : Store 12) (xs o : Word) (j : Nat) :
    pinStore s xs o j 13 = marks j := by simp [pinStore,put]
@[simp] theorem pin_b (s : Store 12) (xs o : Word) (j : Nat) :
    pinStore s xs o j 12 = xs := by simp [pinStore,put]
@[simp] theorem pin_o (s : Store 12) (xs o : Word) (j : Nat) :
    pinStore s xs o j 8 = o := by simp [pinStore,put]

def pinChoose : Block K := test (fun v=> (v (mask 12)).getD false)
  (emitAll 8 (unitRow (13 : Bank 12) true)) (emitAll 8 (unitRow (13 : Bank 12) false))
def pinAdvance : Block 12 := seq (changeOne 12 .pop) (changeOne 13 (.push true))
def pinStep : Block K := seq pinChoose (liftBlock (firstBanks 12 FinalHard.unaryField.work) pinAdvance)
def pins : Block K := loop (nonempty (mask 12)) pinStep

theorem pinStep_runs (s : Store 12) (b : Bool) (xs o : Word) (j : Nat) :
    ∃ t ≤ unitCost j+5, pinStep.Run (twoStores (pinStore s (b::xs) o j) PhysicalFields.blank) t
      (twoStores (pinStore s xs ((fieldsWire (oneFields j b)).reverse++o) (j+1)) PhysicalFields.blank) := by
  let s0 := pinStore s (b::xs) o j
  let out := (fieldsWire (oneFields j b)).reverse++o
  let s1 := pinStore s (b::xs) out j
  obtain ⟨t,ht,em⟩ := unit_runs 8 (13 : Bank 12) s0 j b (by decide) (pin_i ..)
  have mid : put s0 8 ((fieldsWire (oneFields j b)).reverse++s0 8) = s1 := by
    simp [s0,s1,out,pinStore]
  rw [mid] at em
  have picked : pinChoose.Run (twoStores s0 PhysicalFields.blank) (t+1) (twoStores s1 PhysicalFields.blank) := by
    cases b
    · exact test_no (by simp [mask,tops,s0]) em
    · exact test_yes (by simp [mask,tops,s0]) em
  have advance : pinAdvance.Run s1 4 (pinStore s xs out (j+1)) := by
    have first := changeOne_run 12 .pop s1
    have second := changeOne_run 13 (.push true) (put s1 12 (StackOp.pop.apply (s1 12)))
    have r := seq_run first second
    have st : put (put s1 12 (StackOp.pop.apply (s1 12))) 13
        ((StackOp.push true).apply (put s1 12 (StackOp.pop.apply (s1 12)) 13)) = pinStore s xs out (j+1) := by
      funext i
      by_cases e : i=8 <;> by_cases f : i=12 <;> by_cases q : i=13 <;>
        simp_all [s1,pinStore,put,StackOp.apply,marks,List.replicate_succ]
    rw [st] at r; exact r
  exact ⟨_,by omega,seq_run picked (lift_first_run PhysicalFields.blank advance)⟩

def pinsFrom : Nat → Word → List Field
  | _,[] => []
  | i,b::bs => oneFields i b ++ pinsFrom (i+1) bs

theorem pins_runs (s : Store 12) (xs o : Word) (j : Nat) :
    ∃ t ≤ xs.length*(unitCost (j+xs.length)+6)+1,
      pins.Run (twoStores (pinStore s xs o j) PhysicalFields.blank) t
      (twoStores (pinStore s [] ((fieldsWire (pinsFrom j xs)).reverse++o)
        (j+xs.length)) PhysicalFields.blank) := by
  induction xs generalizing j o with
  | nil =>
    have r := loop_done (B:=pinStep) (cond:=nonempty (mask 12))
      (s:=twoStores (pinStore s [] o j) PhysicalFields.blank) (by simp [nonempty,tops,mask])
    exact ⟨1,by simp,by simpa [pins,pinsFrom,fieldsWire] using r⟩
  | cons b bs ih =>
    obtain ⟨t,ht,p⟩ := pinStep_runs s b bs o j
    obtain ⟨u,hu,q⟩ := ih ((fieldsWire (oneFields j b)).reverse++o) (j+1)
    have e : j+1+bs.length=j+(b::bs).length := by simp;omega
    have clock : unitCost j≤unitCost (j+(b::bs).length) := unitCost_mono (Nat.le_add_right ..)
    rw [e] at q hu
    have link := loop_step (cond:=nonempty (mask 12)) (by simp [nonempty,tops,mask]) p q
    refine ⟨t+u+1,?_,?_⟩
    · change t+u+1 ≤ (bs.length+1)*_+1
      rw [Nat.add_mul,one_mul]; omega
    · simpa [pins,pinsFrom,fieldsWire,List.reverse_append,List.append_assoc] using link

theorem pinsFrom_rows (xs : Word) (j : Nat) : pinsFrom j xs =
    (List.ofFn (fun i : Fin xs.length => [(j+i.val,xs.get i)])).flatMap rowFields := by
  induction xs generalizing j with
  | nil => simp [pinsFrom]
  | cons b bs ih =>
    rw [List.ofFn_succ]
    simp only [pinsFrom,List.flatMap_cons]
    rw [ih]
    congr 1
    apply congrArg (List.flatMap rowFields)
    apply congrArg List.ofFn
    funext i
    change [(j+1+i.val,bs.get i)]=[(j+(i.val+1),bs.get i)]
    rw [show j+1+i.val=j+(i.val+1) by omega]

theorem pinsFrom_zero (xs : Word) : pinsFrom 0 xs = (pinRows xs).flatMap rowFields := by
  simpa [pinRows] using pinsFrom_rows xs 0

end WidthPaper.FinalHard.RawTableau.Framing
