import CanonicalGateIntegration

open CNFTrace CNFCompiler

namespace WidthPaper.FinalEmitter

/-- Scans only append gates; the bound is independent of the old table. -/
def GateBound (p : Builder I A) (b : Nat) : Prop :=
  ∀ t, (p.run t).2.length ≤ t.length+b

theorem bound_pure (a : A) : GateBound (pure a : Builder I A) 0 := by
  intro t
  rfl

theorem bound_emit (g : Gate (Register I)) : GateBound (emit g) 1 := by
  intro t
  simp [run_emit]

theorem bound_bind {p : Builder I A} {q : A → Builder I B} {a b : Nat}
    (hp : GateBound p a) (hq : ∀ x, GateBound (q x) b) :
    GateBound (p >>= q) (a+b) := by
  intro t
  change ((q (p.run t).1).run (p.run t).2).2.length ≤ t.length+(a+b)
  have left := hp t
  have right := hq (p.run t).1 (p.run t).2
  omega

theorem bound_weaken {p : Builder I A} {a b : Nat} (h : GateBound p a) (hab : a ≤ b) :
    GateBound p b := fun t => (h t).trans (Nat.add_le_add_left hab _)

theorem bound_select (v : I) (b : Bool) : GateBound (selectBit v b) 1 := by
  cases b
  · exact bound_emit _
  · exact bound_weaken (bound_pure _) (by decide)

theorem bound_addressAnd (f : Fin k → I) (a : Fin (2^k)) (ys : List (Fin k))
    (r : Register I) : GateBound (addressAnd f a ys r) (2*ys.length) := by
  induction ys generalizing r with
  | nil => exact bound_pure _
  | cons y ys ih =>
    unfold addressAnd
    apply bound_weaken (bound_bind (bound_select _ _) (fun _ =>
      bound_bind (bound_emit _) (fun _ => ih _)))
    simp only [List.length_cons]
    omega

theorem bound_addressEq (f : Fin k → I) (a : Fin (2^k)) :
    GateBound (addressEq f a) (1+2*k) := by
  unfold addressEq
  apply bound_bind (bound_emit _)
  intro r
  simpa only [List.length_finRange] using bound_addressAnd f a (List.finRange k) r

theorem bound_xorRows (f : Fin k → I) (js : List (Fin (2^k))) (r : Register I) :
    GateBound (xorRows f js r) ((2*k+2)*js.length) := by
  induction js generalizing r with
  | nil =>
    simpa only [List.length_nil, Nat.mul_zero] using bound_pure (I := I) r
  | cons j js ih =>
    unfold xorRows
    apply bound_weaken (bound_bind (bound_addressEq f j) (fun _ =>
      bound_bind (bound_emit _) (fun _ => ih _)))
    simp only [List.length_cons,Nat.mul_succ]
    omega

def scanCharge (k : Nat) : Nat := (2*k+2)*2^k

theorem bound_excludes (p : Pins I n k)
    (F : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) (b : Bool) :
    GateBound (excludes p F i b) (1+scanCharge k) := by
  unfold excludes
  apply bound_bind (bound_emit _)
  intro r
  apply bound_weaken (bound_xorRows p.address _ r)
  apply Nat.mul_le_mul_left
  simpa only [rowHits,List.length_finRange] using
    List.length_filter_le (fun j => decide ((i,b) ∈ F j)) (List.finRange (2^k))

theorem bound_failure (p : Pins I n k)
    (F : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) :
    GateBound (failureFactor p F i) (5+2*scanCharge k) := by
  unfold failureFactor
  apply bound_weaken
    (bound_bind (bound_excludes p F i true) (fun _ =>
      bound_bind (bound_emit _) (fun _ =>
        bound_bind (bound_excludes p F i false) (fun _ =>
          bound_bind (bound_emit _) (fun _ => bound_emit _)))))
  omega

theorem bound_scanOne (p : Pins I n k)
    (F : Fin (2^k) → Finset (Fin n × Bool)) (xs : List (Fin n)) (l r : Register I) :
    GateBound (scanOne p F xs l r) ((8+2*scanCharge k)*xs.length) := by
  induction xs generalizing l r with
  | nil =>
    simpa only [List.length_nil, Nat.mul_zero] using bound_pure (I := I) (l,r)
  | cons i xs ih =>
    unfold scanOne
    apply bound_weaken
      (bound_bind (bound_emit _) (fun _ =>
        bound_bind (bound_emit _) (fun _ =>
          bound_bind (bound_failure p F i) (fun _ =>
            bound_bind (bound_emit _) (fun _ => ih _ _)))))
    simp only [List.length_cons,Nat.mul_succ]
    omega

theorem bound_scanZero (p : Pins I n k)
    (F : Fin (2^k) → Finset (Fin n × Bool)) (xs : List (Fin n)) (P T r : Register I) :
    GateBound (scanZero p F xs P T r) ((10+2*scanCharge k)*xs.length) := by
  induction xs generalizing P T r with
  | nil =>
    simpa only [List.length_nil, Nat.mul_zero] using bound_pure (I := I) (P,T,r)
  | cons i xs ih =>
    unfold scanZero
    apply bound_weaken
      (bound_bind (bound_emit _) (fun _ =>
        bound_bind (bound_emit _) (fun _ =>
          bound_bind (bound_emit _) (fun _ =>
            bound_bind (bound_emit _) (fun _ =>
              bound_bind (bound_failure p F i) (fun _ =>
                bound_bind (bound_emit _) (fun _ => ih _ _ _)))))))
    simp only [List.length_cons,Nat.mul_succ]
    omega

theorem bound_andAddress (f : Fin k → I) (ys : List (Fin k)) (r : Register I) :
    GateBound (andAddress f ys r) ys.length := by
  induction ys generalizing r with
  | nil => exact bound_pure _
  | cons y ys ih =>
    unfold andAddress
    apply bound_weaken (bound_bind (bound_emit _) (fun _ => ih _))
    simp only [List.length_cons]
    omega

theorem bound_programOne (p : Pins I n k) (F : Fin (2^k) → Finset (Fin n × Bool)) :
    GateBound (programOne p F) (3+(8+2*scanCharge k)*n) := by
  unfold programOne
  apply bound_weaken
    (bound_bind (bound_emit _) (fun _ =>
      bound_bind (bound_emit _) (fun _ =>
        bound_bind (bound_scanOne p F (List.finRange n) _ _) (fun _ => bound_emit _))))
  simp only [List.length_finRange]
  omega

theorem bound_programZero (p : Pins I n k) (tag : I)
    (F : Fin (2^k) → Finset (Fin n × Bool)) :
    GateBound (programZero p tag F) (6+k+(10+2*scanCharge k)*n) := by
  unfold programZero
  apply bound_weaken
    (bound_bind (bound_emit _) (fun _ =>
      bound_bind (bound_emit _) (fun _ =>
        bound_bind (bound_emit _) (fun _ =>
          bound_bind (bound_emit _) (fun _ =>
            bound_bind (bound_scanZero p F (List.finRange n) _ _ _) (fun _ =>
              bound_bind (bound_emit _) (fun _ =>
                bound_bind (bound_andAddress p.address (List.finRange k) _) (fun _ =>
                  bound_emit _))))))))
  simp only [List.length_finRange]
  omega

theorem scheduled_gate_sizes (s : SAT3)
    (h : 0 < (normalized (CanonicalTrace.source s)).length) :
    let p := CanonicalTrace.source s
    let k := addressWidth p
    (Emitter.scheduledNet p false h).gates.size ≤ 3+(8+2*scanCharge k)*p.n ∧
    (Emitter.scheduledNet p true h).gates.size ≤ 6+k+(10+2*scanCharge k)*p.n := by
  dsimp only
  rw [Emitter.scheduledNet_one, Emitter.scheduledNet_zero]
  simp only [Emitter.numberSchedule,List.size_toArray,List.length_map,emittedOne,emittedZero]
  constructor
  · simpa only [List.length_nil,Nat.zero_add] using
      bound_programOne (onePins (CanonicalTrace.source s).n (addressWidth (CanonicalTrace.source s)))
        (CNFTrace.rowClause (CanonicalTrace.source s) h) []
  · simpa only [List.length_nil,Nat.zero_add] using
      bound_programZero (zeroPins (CanonicalTrace.source s).n (addressWidth (CanonicalTrace.source s)))
        (.inr ()) (CNFTrace.rowClause (CanonicalTrace.source s) h) []

end WidthPaper.FinalEmitter
