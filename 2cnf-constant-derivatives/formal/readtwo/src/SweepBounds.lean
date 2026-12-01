import SeekClause
import ClauseEffect
namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open BodyMachine (signedClause signedStream)
open StackBlocks
set_option autoImplicit false
set_option maxHeartbeats 3500000

def sweepSize (x : Raw2CNF) (m : Nat) (out : Word) := m+2*x.word.length+out.length+2

theorem sweep_bound (x : Raw2CNF) (base : Bank Word) (m : Nat) (bd : Bounded base m)
    (q : NumCursor) (live : cursorKeys (keysOf (sourceClauses x)) q) (cs : List NumClause)
    (sub : cs.Sublist (sourceClauses x)) (sel acc : Word) (selBound : sel.length ≤ 2*x.word.length) :
    Bounded (sweepBank base q cs sel acc) (sweepSize x m acc) := by
  have body := (HostMachine.sublist_size sub).trans (source_sizes x).1
  have words : (anchorWord q).length ≤ 2*x.word.length ∧ (tipWord q).length ≤ 2*x.word.length ∧
      (sideWord q).length ≤ 1 := by
    cases q with
    | idle => simp [anchorWord,tipWord,sideWord]
    | anchor a => exact ⟨(key_source x live).2,Nat.zero_le _,Nat.zero_le _⟩
    | tip a v b => exact ⟨(key_source x live.1).2,(key_source x live.2.1).2,by rfl⟩
  obtain ⟨ha,hv,hs⟩ := words
  have base' (j : R) := (bd j).trans (show m ≤ sweepSize x m acc by unfold sweepSize; omega)
  have local' (w : Word) (lim : w.length ≤ 2*x.word.length) :
      w.length ≤ sweepSize x m acc := by unfold sweepSize; omega
  intro j
  fin_cases j <;> first
    | exact base' _
    | exact local' _ body
    | exact local' _ ha
    | exact local' _ hv
    | exact local' _ selBound
    | exact (show (sideWord q).length ≤ sweepSize x m acc by unfold sweepSize; omega)
    | exact (show acc.length ≤ sweepSize x m acc by unfold sweepSize; omega)
    | exact Nat.zero_le _

theorem clause_source (x : Raw2CNF) {c : NumClause} (hc : c ∈ sourceClauses x) :
    c.length ≤ 2 ∧ (∀ l ∈ c, l.2 ≠ []) ∧ (signedClause c).length ≤ 2*x.word.length := by
  have ar : c.length ≤ 2 := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    simpa using x.arity d hd
  have lim := (HostMachine.sublist_size (List.singleton_sublist.mpr hc)).trans (source_sizes x).1
  refine ⟨ar,?_,by simpa [signedStream] using lim⟩
  intro l hl
  apply (key_source x _).1
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

theorem step_bytes {q next : NumCursor} {cs rest : List NumClause} {es : List NumEvent}
    (h : scheduleStep q cs = some (es,next,rest)) : (bytes (emitSchedule q.loc es)).length ≤ 1048 := by
  have count (loc : Word → Option (Fin 3)) (ev : List NumEvent) : (emitSchedule loc ev).length = ev.length := by
    induction ev generalizing loc with | nil => rfl | cons e ev ih => simp [emitSchedule,ih]
  have bound : es.length ≤ 4 := by
    cases q with
    | idle =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        cases c with
        | nil => cases h; decide
        | cons l ls => cases f : findNew (.anchor l.2) (l::ls) <;>
            simp [scheduleStep,anchorNumbered,f] at h <;> obtain ⟨rfl,_,_⟩ := h <;> simp
    | anchor a =>
      cases z : pluck (containsId a) cs with
      | none => simp [scheduleStep,z] at h; obtain ⟨rfl,_,_⟩ := h; simp
      | some p => obtain ⟨c,tail⟩ := p; cases f : findNew (.anchor a) c <;>
          simp [scheduleStep,z,anchorNumbered,f] at h <;> obtain ⟨rfl,_,_⟩ := h <;> simp
    | tip a v b =>
      cases z : pluck (containsId v) cs with
      | none => simp [scheduleStep,z] at h; obtain ⟨rfl,_,_⟩ := h; simp
      | some p => obtain ⟨c,tail⟩ := p; cases f : findNew (.tip a v b) c <;>
          simp [scheduleStep,z,tipNumbered,f] at h <;> obtain ⟨rfl,_,_⟩ := h <;> simp
  have lim := eventWord_length ((emitSchedule q.loc es).map eventNumber)
  rw [List.length_map,count] at lim
  exact lim.trans (Nat.mul_le_mul_left 262 bound)

#print axioms sweep_bound
#print axioms step_bytes
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
