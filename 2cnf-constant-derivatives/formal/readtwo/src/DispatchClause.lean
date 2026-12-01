import HostedClause
import MissHost
import SweepBounds
namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedClause)
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 14000

def dispatch := branch (occupied selected) processClause miss
def dispatchFactor := clauseFactor+releaseHost.factor+4

private theorem next_hit (x : Raw2CNF) (base : Bank Word) (m : Nat) (bd : Bounded base m)
    (q : NumCursor) (cs : List NumClause) (acc : Word) (c : NumClause)
    (live : cursorKeys (keysOf (sourceClauses x)) q) (sub : cs.Sublist (sourceClauses x))
    (mem : c ∈ sourceClauses x) (meet : c = [] ∨ ∃ l ∈ c, ((startHost q c).loc l.2).isSome = true) :
    ∃ t ≤ dispatchFactor*(sweepSize x m acc+1), Exec dispatch (sweepBank base q cs (signedClause c) acc) t
      (sweepBank base (hostedNext (startHost q c) c) cs []
        ((bytes (localChunk (startHost q c) c)).reverse++startBytes q c acc)) := by
  obtain ⟨ar,keys,lim⟩ := clause_source x mem
  have act : q ≠ .idle → anchorWord q ≠ [] := by
    cases q with
    | idle => simp
    | anchor a => exact fun _ => (key_source x live).1
    | tip a v b => exact fun _ => (key_source x live.1).1
  have ok : validTip (startHost q c) := by
    cases q with
    | idle | anchor => cases c <;> trivial
    | tip a v b => cases c <;> exact (key_source x live.2.1).1
  obtain ⟨t,ht,run⟩ := consume_host base q cs acc c _ (sweep_bound x base m bd q live cs sub _ acc lim)
    ar keys act meet ok
  have test : occupied selected (tops (sweepBank base q cs (signedClause c) acc)) = true := by
    change (signedClause c).head?.isSome = true
    simp [signedClause]
  refine ⟨_,?_,exe_yes _ _ _ test run⟩
  unfold dispatchFactor
  rw [Nat.add_mul,Nat.add_mul]
  omega

private theorem no_hit (r s : Bank Word) (t m : Nat) (test : r selected = [])
    (lim : t ≤ releaseHost.factor*(m+1)) (run : Exec miss r t s) :
    ∃ u ≤ dispatchFactor*(m+1), Exec dispatch r u s := by
  have tt : occupied selected (tops r) = false := by simp [occupied,tops,test]
  refine ⟨_,?_,exe_no _ _ _ tt run⟩
  unfold dispatchFactor
  rw [Nat.add_mul,Nat.add_mul]
  omega

private theorem meets_key (q : NumCursor) (key : Word) (c : NumClause) (loc : (q.loc key).isSome = true)
    (hit : containsId key c = true) : ∃ l ∈ c, (q.loc l.2).isSome = true := by
  obtain ⟨l,hl,h⟩ := List.any_eq_true.mp hit
  exact ⟨l,hl,(beq_iff_eq.mp h).symm ▸ loc⟩

theorem dispatch_step (x : Raw2CNF) (base : Bank Word) (m : Nat) (bd : Bounded base m)
    (q next : NumCursor) (cs rest : List NumClause) (acc : Word) (es : List NumEvent)
    (sub : cs.Sublist (sourceClauses x)) (live : cursorKeys (keysOf (sourceClauses x)) q)
    (step : scheduleStep q cs = some (es,next,rest)) :
    ∃ t ≤ dispatchFactor*(sweepSize x m acc+1), Exec dispatch (sought base q cs acc) t
      (sweepBank base next rest [] ((bytes (emitSchedule q.loc es)).reverse++acc)) := by
  have sub' := (schedule_invariant sub live step).1
  cases q with
  | idle =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      have mem := sub.subset (List.mem_cons_self (a := c) (l := cs))
      cases c with
      | nil =>
        cases step
        exact next_hit x base m bd .idle _ acc [] live sub' mem (Or.inl rfl)
      | cons l ls =>
        simp only [scheduleStep,Option.some.injEq,Prod.mk.injEq] at step
        obtain ⟨rfl,rfl,rfl⟩ := step
        have hit := next_hit x base m bd .idle cs acc (l::ls) live sub' mem
          (Or.inr ⟨l,by simp,by simp [startHost,NumCursor.loc]⟩)
        have loc : updateNumbered NumCursor.idle.loc (.introduce l.2 0) = (NumCursor.anchor l.2).loc := by
          funext i
          by_cases h : i = l.2 <;> simp [NumCursor.loc,updateNumbered,Function.update_apply,h]
        obtain ⟨ev,nx⟩ := anchor_chunk l.2 (l::ls)
        rw [nx]
        simp only [emitSchedule,emitNumbered,loc,ev]
        have cat (s : List Event) : (bytes (.introduce 0::s)).reverse++acc = (bytes s).reverse++false::acc := by
          rw [show Event.introduce 0::s = [.introduce 0]++s by rfl,bytes_append,List.reverse_append,List.append_assoc]
          rfl
        rw [cat]
        exact hit
  | anchor a =>
    cases h : pluck (containsId a) cs with
    | none =>
      simp only [scheduleStep,h,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨rfl,rfl,rfl⟩ := step
      obtain ⟨t,ht,run⟩ := release_anchor base a cs acc _ (sweep_bound x base m bd _ live cs sub [] acc (Nat.zero_le _))
      simpa only [sought,returned,h] using no_hit _ _ t _ rfl ht run
    | some p =>
      obtain ⟨c,tail⟩ := p
      simp only [scheduleStep,h,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨rfl,rfl,rfl⟩ := step
      obtain ⟨test,perm⟩ := pluck_some h
      have mem := sub.subset (perm.mem_iff.mpr List.mem_cons_self)
      have meet := meets_key (.anchor a) a c (by simp [NumCursor.loc]) test
      obtain ⟨ev,nx⟩ := anchor_chunk a c
      rw [ev,nx]
      simpa only [sought,returned,h] using next_hit x base m bd (.anchor a) tail acc c live sub' mem (Or.inr meet)
  | tip a v b =>
    cases h : pluck (containsId v) cs with
    | none =>
      simp only [scheduleStep,h,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨rfl,rfl,rfl⟩ := step
      obtain ⟨t,ht,run⟩ := release_tip base a v b cs acc _ (key_source x live.2.1).1
        (sweep_bound x base m bd _ live cs sub [] acc (Nat.zero_le _))
      simpa only [sought,returned,h] using no_hit _ _ t _ rfl ht run
    | some p =>
      obtain ⟨c,tail⟩ := p
      simp only [scheduleStep,h,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨rfl,rfl,rfl⟩ := step
      obtain ⟨test,perm⟩ := pluck_some h
      have mem := sub.subset (perm.mem_iff.mpr List.mem_cons_self)
      have meet := meets_key (.tip a v b) v c (by simp [NumCursor.loc,Ne.symm live.2.2]) test
      obtain ⟨ev,nx⟩ := tip_chunk a v b c
      rw [ev,nx]
      simpa only [sought,returned,h] using next_hit x base m bd (.tip a v b) tail acc c live sub' mem (Or.inr meet)

#print axioms dispatch_step
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
