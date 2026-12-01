import DispatchClause

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedStream signedClause)
set_option autoImplicit false
set_option maxHeartbeats 3200000

def sweepTest : Test := fun t => (t src).isSome || (t anchor).isSome
def iterationTime (x : Raw2CNF) (m cap : Nat) :=
  1440*(x.word.length+1)+16+dispatchFactor*(m+2*x.word.length+cap+3)

private theorem stopped {q : NumCursor} {cs : List NumClause} (h : scheduleStep q cs = none) :
    q = .idle ∧ cs = [] := by
  cases q with
  | idle =>
    cases cs with
    | nil => exact ⟨rfl,rfl⟩
    | cons c cs => cases c <;> contradiction
  | anchor a => cases z : pluck (containsId a) cs with
    | none => simp [scheduleStep,z] at h
    | some p => obtain ⟨c,rest⟩ := p; simp [scheduleStep,z] at h
  | tip a v b => cases z : pluck (containsId v) cs with
    | none => simp [scheduleStep,z] at h
    | some p => obtain ⟨c,rest⟩ := p; simp [scheduleStep,z] at h

private theorem active_test (x : Raw2CNF) (base : Bank Word) (q : NumCursor) (cs : List NumClause) (out : Word)
    (live : cursorKeys (keysOf (sourceClauses x)) q) (go : q = .idle → cs ≠ []) :
    sweepTest (tops (sweepBank base q cs [] out)) = true := by
  change ((signedStream cs).head?.isSome || (anchorWord q).head?.isSome) = true
  cases q with
  | idle =>
    cases cs with
    | nil => exact False.elim (go rfl rfl)
    | cons c cs => simp [signedStream,signedClause,anchorWord]
  | anchor a =>
    have h : a.head?.isSome = true := by simpa using (key_source x live).1
    simp [anchorWord,h]
  | tip a v b =>
    have h : a.head?.isSome = true := by simpa using (key_source x live.1).1
    simp [anchorWord,h]

theorem clocked_loop (x : Raw2CNF) (base : Bank Word) (m cap n : Nat) (bd : Bounded base m)
    (q : NumCursor) (cs : List NumClause) (out : Word) (sub : cs.Sublist (sourceClauses x))
    (live : cursorKeys (keysOf (sourceClauses x)) q) (fuel : 3*cs.length+cursorRank q < n)
    (room : out.length+1048*n ≤ cap) :
    ∃ t ≤ 1+n*iterationTime x m cap, Exec scheduleAll (sweepBank base q cs [] out) t
      (sweepBank base .idle [] [] ((bytes (cursorEvents n q cs)).reverse++out)) := by
  induction n generalizing q cs out with
  | zero => omega
  | succ n ih =>
    cases step : scheduleStep q cs with
    | none =>
      obtain ⟨rfl,rfl⟩ := stopped step
      simp only [cursorEvents,step]
      exact ⟨1,by omega,exe_stop sweepTest (takeHost++dispatch) _ rfl⟩
    | some p =>
      obtain ⟨es,next,rest⟩ := p
      have go : q = .idle → cs ≠ [] := by rintro rfl rfl; contradiction
      obtain ⟨s',l',decr⟩ := schedule_invariant sub live step
      obtain ⟨a,ha,pick⟩ := take_clause x base q cs out sub live go
      obtain ⟨b,hb,emit⟩ := dispatch_step x base m bd q next cs rest out es sub live step
      let more := (bytes (emitSchedule q.loc es)).reverse++out
      have added := step_bytes step
      have room' : more.length+1048*n ≤ cap := by
        simp only [more,List.length_append,List.length_reverse]
        omega
      obtain ⟨c,hc,tail⟩ := ih next rest more s' l' (by omega) room'
      have all := exe_again sweepTest (takeHost++dispatch) (active_test x base q cs out live go)
        (exe_append pick emit) tail
      have clock : 1+(a+b)+1+c ≤ 1+(n+1)*iterationTime x m cap := by
        have mono := Nat.mul_le_mul_left dispatchFactor (show sweepSize x m out+1 ≤ m+2*x.word.length+cap+3 by
          unfold sweepSize; omega)
        rw [Nat.add_mul,Nat.one_mul]
        unfold iterationTime at *
        omega
      refine ⟨_,clock,?_⟩
      simpa only [cursorEvents,step,bytes_append,List.reverse_append,List.append_assoc,more] using all

/-- Start at the actual idle cursor and charge the complete loop to the original word. -/
theorem schedule_source (x : Raw2CNF) (base : Bank Word) (m : Nat) (bd : Bounded base m) :
    let cs := sourceClauses x
    let n := 3*cs.length+1
    ∃ t ≤ 1+n*iterationTime x m (1048*n), Exec scheduleAll (sweepBank base .idle cs [] []) t
      (sweepBank base .idle [] [] (bytes (compileNumeric cs)).reverse) := by
  intro cs n
  obtain ⟨t,ht,run⟩ := clocked_loop x base m (1048*n) n bd .idle cs [] (List.Sublist.refl _) trivial
    (by change 3*cs.length+0 < 3*cs.length+1; omega) (by simp)
  have eq : cursorEvents n .idle cs = compileNumeric cs := cursor_events_exact n .idle cs cs (List.Sublist.refl _) trivial
  rw [eq,List.append_nil] at run
  exact ⟨t,ht,run⟩

#print axioms clocked_loop
#print axioms schedule_source
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
