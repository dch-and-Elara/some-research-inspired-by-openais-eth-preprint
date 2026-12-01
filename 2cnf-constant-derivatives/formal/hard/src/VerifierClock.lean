import VerifierInputBridge

namespace WidthPaper

/-- Bounded interpretation of the actual transition table. This is a
semantic evaluator, with no oracle call or variable-width atomic step. -/
def Machine.runBound (M : Machine) (s : Frame M) : Nat → Option (Nat × Word)
  | 0 => none
  | f+1 =>
    match M.action s.state (fun j => (s.stack j).head?) with
    | none => some (1,s.stack ⟨1,by omega⟩)
    | some (q,ops) => (M.runBound ⟨q,fun j => (ops j).apply (s.stack j)⟩ f).map
      (fun (t,out) => (t+1,out))

theorem Machine.runBound_sound {M : Machine} {s : Frame M} {f t : Nat} {o : Word}
    (h : M.runBound s f = some (t,o)) : t ≤ f ∧ M.Runs s t o := by
  induction f generalizing s t o with
  | zero => simp [Machine.runBound] at h
  | succ f ih =>
    cases he : M.action s.state (fun j => (s.stack j).head?) with
    | none =>
      simp only [Machine.runBound,he,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨Nat.succ_le_succ (Nat.zero_le _),.halt he⟩
    | some next =>
      rcases next with ⟨q,ops⟩
      cases hr : M.runBound ⟨q,fun j => (ops j).apply (s.stack j)⟩ f with
      | none => simp [Machine.runBound,he,hr] at h
      | some result =>
        rcases result with ⟨u,out⟩
        simp only [Machine.runBound,he,hr,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨hs,hp⟩ := ih hr
        exact ⟨Nat.succ_le_succ hs,.next he hp⟩

theorem Machine.runBound_complete {M : Machine} {s : Frame M} {t f : Nat} {o : Word}
    (h : M.Runs s t o) (ht : t ≤ f) : M.runBound s f = some (t,o) := by
  induction h generalizing f with
  | halt h =>
    cases f with
    | zero => omega
    | succ f => simp [Machine.runBound,h]
  | next h _ ih =>
    cases f with
    | zero => omega
    | succ f => simp [Machine.runBound,h,ih (Nat.le_of_succ_le_succ ht)]

def Program.runBound : Program → Word → Nat → Option (Nat × Word)
  | .primitive m, word, fuel => m.runBound (m.initial word) fuel
  | .then p q, word, fuel => do
    let (left,mid) ← p.runBound word fuel
    if left+1 ≤ fuel then
      let (right,out) ← q.runBound mid (fuel-left-1)
      some (left+1+right,out)
    else none

theorem Program.runBound_sound {p : Program} {w out : Word} {f t : Nat}
    (h : p.runBound w f = some (t,out)) : t ≤ f ∧ p.Runs w t out := by
  induction p generalizing w out f t with
  | primitive M =>
    obtain ⟨h₁,h₂⟩ := Machine.runBound_sound h
    exact ⟨h₁,.primitive h₂⟩
  | «then» p q ihp ihq =>
    cases hleft : p.runBound w f with
    | none => simp [Program.runBound,hleft] at h
    | some lt =>
      rcases lt with ⟨l,mid⟩
      by_cases hl : l+1 ≤ f
      · cases hright : q.runBound mid (f-l-1) with
        | none => simp [Program.runBound,hleft,hl,hright] at h
        | some rt =>
          rcases rt with ⟨r,result⟩
          simp [Program.runBound,hleft,hl,hright] at h
          rcases h with ⟨rfl,rfl⟩
          obtain ⟨_,hp⟩ := ihp hleft
          obtain ⟨hr,hq⟩ := ihq hright
          exact ⟨by omega,.then hp hq⟩
      · simp [Program.runBound,hleft,hl] at h

theorem Program.runBound_complete {p : Program} {w out : Word} {t f : Nat}
    (h : p.Runs w t out) (ht : t ≤ f) : p.runBound w f = some (t,out) := by
  induction h generalizing f with
  | primitive hp => exact Machine.runBound_complete hp ht
  | @«then» p q input mid output a b hp hq ihp ihq =>
    have ha : a ≤ f := by omega
    have ha' : a+1 ≤ f := by omega
    have hb : b ≤ f-a-1 := by omega
    simp [Program.runBound,ihp ha,ihq hb,ha']

def verifyAt (p : Program) (C d : Nat) (x witness : Word) : Bool :=
  match p.runBound (pairWord x witness) (C*((pairWord x witness).length+2)^d) with
  | some (_,out) => out == [true]
  | none => false

theorem verifyAt_iff (p : Program) (C d : Nat) (x witness : Word) :
    verifyAt p C d x witness = true ↔
      ∃ t ≤ C*((pairWord x witness).length+2)^d,p.Runs (pairWord x witness) t [true] := by
  constructor
  · unfold verifyAt
    split
    · rename_i t out hr
      intro h
      have he : out = [true] := beq_iff_eq.mp h
      have ⟨ht,run⟩ := Program.runBound_sound hr
      exact ⟨t,ht,he ▸ run⟩
    · simp
  · rintro ⟨t,ht,hr⟩
    simp [verifyAt,Program.runBound_complete hr ht]


def verifyFixed (p : Program) (C d : Nat) (x : Word)
    (bits : Fin (importedWitnessWidth C d x.length) → Bool) : Bool :=
  match unpadWitness (List.ofFn bits) with
  | none => false
  | some w =>
    if w.length ≤ witnessCapacity C d x then verifyAt p C d x w else false

theorem verifyFixed_iff (p : Program) (C d : Nat) (x : Word) :
    (∃ bits, verifyFixed p C d x bits = true) ↔
      ∃ witness, witness.length ≤ witnessCapacity C d x ∧
        ∃ t ≤ C*((pairWord x witness).length+2)^d,p.Runs (pairWord x witness) t [true] := by
  rw [verifier_import_width]
  apply exists_congr
  intro bits
  unfold verifyFixed
  cases h : unpadWitness (List.ofFn bits) with
  | none => simp
  | some w => simp [verifyAt_iff]

end WidthPaper
