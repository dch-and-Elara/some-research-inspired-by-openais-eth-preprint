import RawGatePipeline
import ScheduleNumeralOutput
namespace WidthPaper.FinalHard.RawTableau.PhysicalFields
open WidthPaper.Emitter WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.Normalize WidthPaper.ReadTwo WidthPaper.ReductionComplete.StackWire
open RawTableau.CounterStack
set_option autoImplicit false

/-- Code constants and addresses of live unary registers. Numerals are never
directly embedded as a function of the input. Their conversion is physically charged. -/
inductive Arg (d : Nat) where
  | fixed (field : Field)
  | live (reg : Bank d)

def value {d : Nat} (f : Bank d → Nat) : Arg d → Field
  | .fixed x => x
  | .live i => natField (f i)

def bound {d : Nat} (f : Bank d → Nat) : Arg d → Nat
  | .fixed x => 2*x.wire.length+1
  | .live i => let n:=f i; 18*n+16*(8*(n+1)^2+2)+8

def blank : Store FinalHard.unaryField.work := fun _ => []

def ready {d : Nat} (dst : Bank d) (f : Bank d → Nat) (s : Store d) : Arg d → Prop
  | .fixed _ => True
  | .live i => i ≠ dst ∧ s i = marks (f i)

def emit {d : Nat} (dst : Bank d) : Arg d → Block (d + FinalHard.unaryField.work + 2)
  | .fixed x => liftBlock (firstBanks d FinalHard.unaryField.work) (pushWord dst x.wire)
  | .live i => appendNumeralField i dst

theorem emit_runs {d : Nat} (dst : Bank d) (f : Bank d → Nat) (s : Store d) (a : Arg d)
    (h : ready dst f s a) : ∃ t ≤ bound f a,
      (emit dst a).Run (twoStores s blank) t (twoStores (put s dst ((value f a).wire.reverse++s dst)) blank) := by
  cases a with
  | fixed x => exact ⟨_,le_rfl,lift_first_run blank (pushWord_runs dst x.wire s)⟩
  | live i => exact appendNumeralField_runs s i dst (f i) h.2

def emitAll {d : Nat} (dst : Bank d) : List (Arg d) → Block (d + FinalHard.unaryField.work + 2)
  | [] => skip
  | a::as => seq (emit dst a) (emitAll dst as)

theorem emitAll_runs {d : Nat} (dst : Bank d) (f : Bank d → Nat) (s : Store d) (xs : List (Arg d))
    (h : ∀ a ∈ xs, ready dst f s a) : ∃ t ≤ (xs.map (bound f)).sum+1,
      (emitAll dst xs).Run (twoStores s blank) t
        (twoStores (put s dst ((fieldsWire (xs.map (value f))).reverse++s dst)) blank) := by
  induction xs generalizing s with
  | nil =>
    have e : put s dst (s dst) = s := by funext i; by_cases hi : i=dst <;> simp_all [put]
    simpa [emitAll,fieldsWire,e] using (show ∃ t ≤ 1, skip.Run (twoStores s blank) t (twoStores s blank) from
      ⟨_,le_rfl,skip_run _⟩)
  | cons x xs ih =>
    have first := emit_runs dst f s x (h _ (by simp))
    let s' := put s dst ((value f x).wire.reverse++s dst)
    have tail (a : Arg d) (ha : a ∈ xs) : ready dst f s' a := by
      have hh := h a (List.mem_cons_of_mem _ ha)
      cases a with
      | fixed a => trivial
      | live i => exact ⟨hh.1,(put_other _ hh.1 _).trans hh.2⟩
    obtain ⟨t,ht,A⟩ := first
    obtain ⟨u,hu,B⟩ := ih s' tail
    have r := seq_run A B
    unfold s' at r
    simp only [put_here,put_again] at r
    have g : (fieldsWire ((x::xs).map (value f))).reverse++s dst =
        (fieldsWire (xs.map (value f))).reverse++((value f x).wire.reverse++s dst) := by
      simp [fieldsWire,List.reverse_append,List.append_assoc]
    rw [←g] at r
    exact ⟨_,by simp only [List.map_cons,List.sum_cons]; omega,r⟩

/-- Fixed-format row of the ternary NAND/LUT definition, with dynamic
global variable numbers loaded from physical registers. -/
def row {d : Nat} (x y z : Bank d) (sx sy sz : Bool) : List (Arg d) :=
  [.fixed (natField 3),.fixed (.bit sx),.live x,.fixed (.bit sy),.live y,.fixed (.bit sz),.live z]

def unitRow {d : Nat} (x : Bank d) (sign : Bool) : List (Arg d) :=
  [.fixed (natField 1),.fixed (.bit sign),.live x]

def fourRows {d : Nat} (x y z : Bank d) (lut : Bool → Bool → Bool) : List (Arg d) :=
  row x y z true true (lut false false) ++ row x y z true false (lut false true) ++
  row x y z false true (lut true false) ++ row x y z false false (lut true true)

/-- All fixed row words have length at most 6, and every live literal address
is at most M; one complete four-row gate packet has polynomial physical cost. -/
theorem fourRows_runs {d : Nat} (dst x y z : Bank d) (f : Bank d → Nat) (s : Store d)
    (lut : Bool → Bool → Bool) (M : Nat)
    (live : ∀ i, i=x ∨ i=y ∨ i=z → i≠dst ∧ s i=marks (f i) ∧ f i ≤ M) :
    ∃ t ≤ 28*(18*M+16*(8*(M+1)^2+2)+8)+1,
      (emitAll dst (fourRows x y z lut)).Run (twoStores s blank) t
      (twoStores (put s dst ((fieldsWire ((fourRows x y z lut).map (value f))).reverse++s dst)) blank) := by
  have which (i : Bank d) (hi : Arg.live i ∈ fourRows x y z lut) : i=x ∨ i=y ∨ i=z := by
    simpa [fourRows,row,or_assoc,or_left_comm,or_comm] using hi
  have ok (a : Arg d) (ha : a ∈ fourRows x y z lut) : ready dst f s a := by
    cases a with
    | fixed _ => trivial
    | live i => exact ⟨(live i (which i ha)).1,(live i (which i ha)).2.1⟩
  have bounded (a : Arg d) (ha : a ∈ fourRows x y z lut) : bound f a ≤ 18*M+16*(8*(M+1)^2+2)+8 := by
    cases a with
    | live i =>
      have h := (live i (which i ha)).2.2
      have sq : (f i+1)^2 ≤ (M+1)^2 := Nat.pow_le_pow_left (by omega) 2
      simp only [bound]
      omega
    | fixed p =>
      have tags : p = natField 3 ∨ ∃ b,p = Field.bit b := by
        simp only [fourRows,row,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
          Arg.fixed.injEq,reduceCtorEq] at ha
        repeat' rcases ha with ha|ha
        all_goals first | exact Or.inl rfl | exact Or.inr ⟨_,rfl⟩
      rcases tags with rfl | ⟨b,rfl⟩
      · have sz : (natField 3).wire.length ≤ 10 := by decide
        simp only [bound]; omega
      · have sz : (Field.bit b).wire.length=2 := rfl
        simp only [bound,sz]; omega
  have sumle (as : List (Arg d))
      (fit : ∀ a ∈ as, bound f a ≤ 18*M+16*(8*(M+1)^2+2)+8) :
      (as.map (bound f)).sum ≤ as.length*(18*M+16*(8*(M+1)^2+2)+8) := by
    induction as with
    | nil => simp
    | cons a as ih =>
      have t := ih (fun _ hm=>fit _ (List.mem_cons_of_mem _ hm))
      have h := fit a (by simp)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  obtain ⟨t,ht,run⟩ := emitAll_runs dst f s (fourRows x y z lut) ok
  have le := sumle _ bounded
  change (List.map _ _).sum ≤ 28*_ at le
  exact ⟨t,by omega,run⟩

end WidthPaper.FinalHard.RawTableau.PhysicalFields
#print axioms WidthPaper.FinalHard.RawTableau.PhysicalFields.fourRows_runs
