import DenseInputGateCount

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks CNFTrace CNFCompiler

private def AppendOnly {I A : Type} (p : Builder I A) : Prop :=
  ∀ s, ∃ rest, (p.run s).2 = s++rest

private theorem app_pure {I A : Type} (x : A) : AppendOnly (pure x : Builder I A) :=
  fun s => ⟨[],(List.append_nil s).symm⟩

private theorem app_emit {I : Type} (g : Gate (Register I)) : AppendOnly (emit g) :=
  fun _ => ⟨[g],rfl⟩

private theorem app_bind {I A B : Type} {p : Builder I A} {q : A → Builder I B}
    (hp : AppendOnly p) (hq : ∀ a, AppendOnly (q a)) : AppendOnly (p >>= q) := by
  intro t
  obtain ⟨a,ha⟩ := hp t
  obtain ⟨b,hb⟩ := hq (p.run t).1 (p.run t).2
  refine ⟨a++b,?_⟩
  change ((q (p.run t).1).run (p.run t).2).2 = _
  rw [hb,ha,List.append_assoc]

private theorem app_selectBit {I : Type} (p : I) (b : Bool) : AppendOnly (selectBit p b) := by
  unfold selectBit
  split
  · exact app_pure _
  · exact app_emit _

private theorem app_addressAnd {I : Type} {k : Nat}
    (pin : Fin k → I) (j : Fin (2^k)) (ys : List (Fin k)) (acc : Register I) :
    AppendOnly (addressAnd pin j ys acc) := by
  induction ys generalizing acc with
  | nil => exact app_pure _
  | cons y rest ih =>
    exact app_bind (app_selectBit _ _) (fun _ => app_bind (app_emit _) (fun _ => ih _))

private theorem app_addressEq {I : Type} {k : Nat} (pin : Fin k → I) (j : Fin (2^k)) :
    AppendOnly (addressEq pin j) :=
  app_bind (app_emit _) (fun one => app_addressAnd pin j _ one)

private theorem app_xorRows {I : Type} {k : Nat} (pin : Fin k → I)
    (ys : List (Fin (2^k))) (acc : Register I) :
    AppendOnly (xorRows pin ys acc) := by
  induction ys generalizing acc with
  | nil => exact app_pure _
  | cons y rest ih =>
    exact app_bind (app_addressEq pin y) (fun _ => app_bind (app_emit _) (fun _ => ih _))

private theorem app_excludes {I : Type} {n k : Nat} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) (v : Bool) :
    AppendOnly (excludes p rows i v) :=
  app_bind (app_emit _) (fun _ => app_xorRows p.address _ _)

private theorem app_failure {I : Type} {n k : Nat} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) :
    AppendOnly (failureFactor p rows i) :=
  app_bind (app_excludes p rows i true) (fun _ => app_bind (app_emit _)
    (fun _ => app_bind (app_excludes p rows i false) (fun _ => app_bind (app_emit _) (fun _ => app_emit _))))

private theorem app_scanOne {I : Type} {n k : Nat} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (ys : List (Fin n)) (l r : Register I) :
    AppendOnly (scanOne p rows ys l r) := by
  induction ys generalizing l r with
  | nil => exact app_pure _
  | cons i rest ih =>
    exact app_bind (app_emit _) (fun _ => app_bind (app_emit _) (fun _ =>
      app_bind (app_failure p rows i) (fun _ => app_bind (app_emit _) (fun _ => ih _ _))))

private theorem app_scanZero {I : Type} {n k : Nat} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (ys : List (Fin n)) (l m r : Register I) :
    AppendOnly (scanZero p rows ys l m r) := by
  induction ys generalizing l m r with
  | nil => exact app_pure _
  | cons i rest ih =>
    exact app_bind (app_emit _) (fun _ => app_bind (app_emit _) (fun _ =>
      app_bind (app_emit _) (fun _ => app_bind (app_emit _) (fun _ =>
        app_bind (app_failure p rows i) (fun _ => app_bind (app_emit _) (fun _ => ih _ _ _))))))

private theorem app_andAddress {I : Type} {k : Nat} (pin : Fin k → I)
    (ys : List (Fin k)) (acc : Register I) :
    AppendOnly (andAddress pin ys acc) := by
  induction ys generalizing acc with
  | nil => exact app_pure _
  | cons i rest ih => exact app_bind (app_emit _) (fun _ => ih _)

def seedBits (zero : Bool) : List Bool :=
  if zero then [true,true,true,false] else [true,true]

private def seedGates {I : Type} (zero : Bool) : List (Gate I) :=
  (seedBits zero).map Gate.const

private theorem initialOne {I : Type} {n k : Nat} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) :
    ∃ tail : Table I, ((programOne p rows).run []).2 = seedGates false++tail := by
  let rest : Builder I (Register I) := do
    let (l,r) ← scanOne p rows (List.finRange n) (.inr 0) (.inr 1)
    emit (.xor l r)
  have app : AppendOnly rest := app_bind (app_scanOne p rows _ _ _)
    (fun v => by rcases v with ⟨l,r⟩; exact app_emit _)
  exact app (seedGates false)

private theorem initialZero {I : Type} {n k : Nat} (p : Pins I n k) (tag : I)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) :
    ∃ tail : Table I, ((programZero p tag rows).run []).2 = seedGates true++tail := by
  let rest : Builder I (Register I) := do
    let (_,t,r) ← scanZero p rows (List.finRange n) (.inr 2) (.inr 3) (.inr 1)
    let tagged ← emit (.and t (.inl tag))
    let guarded ← andAddress p.address (List.finRange k) tagged
    emit (.xor guarded r)
  have app : AppendOnly rest := app_bind (app_scanZero p rows _ _ _ _) (fun v => by
    rcases v with ⟨l,t,r⟩
    exact app_bind (app_emit _) (fun _ =>
      app_bind (app_andAddress p.address _ _) (fun _ => app_emit _)))
  exact app (seedGates true)

theorem scheduledSeed_exact (s : SAT3) (z : Bool) (h : 0 < (normalized s).length) :
    ∃ rest : List (Gate Nat), (Emitter.scheduledNet s z h).gates.toList = seedGates z ++ rest := by
  cases z
  · obtain ⟨r,hr⟩ := initialOne (onePins s.n (addressWidth s)) (Emitter.cachedRows s h).get
    let f := Emitter.registerNumber (publicRankOne (n:=s.n) (k:=addressWidth s)) (2*s.n+addressWidth s)
    refine ⟨r.map (Emitter.numberGate f),?_⟩
    change (((programOne (onePins s.n (addressWidth s)) (Emitter.cachedRows s h).get).run []).2.map
      (Emitter.numberGate f)).toArray.toList = _
    rw [List.toList_toArray,hr,List.map_append]
    rfl
  · obtain ⟨r,hr⟩ := initialZero (zeroPins s.n (addressWidth s)) (.inr ()) (Emitter.cachedRows s h).get
    let f := Emitter.registerNumber (publicRankZero (n:=s.n) (k:=addressWidth s)) (2*s.n+addressWidth s+1)
    refine ⟨r.map (Emitter.numberGate f),?_⟩
    change (((programZero (zeroPins s.n (addressWidth s)) (.inr ()) (Emitter.cachedRows s h).get).run []).2.map
      (Emitter.numberGate f)).toArray.toList = _
    rw [List.toList_toArray,hr,List.map_append]
    rfl

/-- The internal gate tag 00 denotes a constant and is followed by
its Boolean value. This word is the initial constant part only. -/
def seedWire (zero : Bool) : Word := (seedBits zero).flatMap (fun b => [false,false,b])

private def pushBits (w : Word) : Block 0 :=
  w.foldr (fun b rest => (changeOne 1 (.push b)).seq rest) Block.skip

private theorem pushBits_runs (w : Word) (s : Store 0) :
    (pushBits w).Run s (2*w.length+1) (put s 1 (w.reverse++s 1)) := by
  induction w generalizing s with
  | nil => simpa only [pushBits,List.foldr_nil,List.reverse_nil,List.nil_append,put_same] using Block.skip_run s
  | cons b tail ih =>
    have hp := changeOne_run 1 (.push b) s
    have hs := ih (put s 1 (b::s 1))
    have r := Block.seq_run hp hs
    have t : 2+(2*tail.length+1) = 2*(b::tail).length+1 := by simp; omega
    rw [t] at r
    simpa only [pushBits,List.foldr_cons,StackOp.apply,put_here,put_again,
      List.reverse_cons,List.append_assoc,List.singleton_append] using r

def seedMachine (zero : Bool) : Machine := (pushBits (seedWire zero).reverse).machine

theorem seedMachine_runs (zero : Bool) (input : Word) :
    (seedMachine zero).Runs ((seedMachine zero).initial input)
      (2*(seedWire zero).length+1) (seedWire zero) := by
  let b := pushBits (seedWire zero).reverse
  let s := (b.machine.initial input).stack
  have run := (pushBits_runs (seedWire zero).reverse s).physical
  simpa only [List.length_reverse,List.reverse_reverse,put_here,show s 1 = [] from rfl,
    List.append_nil] using run

#print axioms scheduledSeed_exact
#print axioms seedMachine_runs

end WidthPaper.ReductionComplete.Normalize

