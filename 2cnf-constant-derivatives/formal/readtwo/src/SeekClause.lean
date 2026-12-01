import CursorHost
import ShortcutEndpoint

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedStream signedClause)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def sourceClauses (x : Raw2CNF) := x.clauses.map (List.map recordOf)
def liveKey : NumCursor → Word
  | .anchor a => a
  | .tip _ v _ => v
  | .idle => []

theorem key_source (x : Raw2CNF) {key : Word} (h : key ∈ keysOf (sourceClauses x)) :
    key ≠ [] ∧ key.length ≤ 2*x.word.length := by
  have orig := h
  rw [sourceClauses,keysOf_records] at orig
  change key ∈ (incidences x.clauses).map StackRawKeys.key at orig
  obtain ⟨i,_,eq⟩ := List.mem_map.mp orig
  have pos : key ≠ [] := by
    rw [← eq]
    change StackHeader.payload i.val ≠ []
    have p := StackCanonical.payload_canonical i.val
    intro bad
    rw [bad] at p
    contradiction
  have f := ((List.singleton_sublist.mpr h).flatMap StackLookup.field).length_le
  have bound : key.length ≤ (StackLookup.field key).length := by
    have any (w : Word) : w.length ≤ (StackLookup.field w).length := by
      induction w with | nil => decide | cons b w ih => simp only [StackLookup.field,List.length_cons]; omega
    exact any key
  have lim := (occurrence_size (sourceClauses x)).trans (source_sizes x).1
  exact ⟨pos,bound.trans ((by simpa [OccurrenceBank.keysWord] using f : (StackLookup.field key).length ≤
    (OccurrenceBank.keysWord (keysOf (sourceClauses x))).length).trans lim)⟩

def sought (base : Bank Word) (q : NumCursor) (cs : List NumClause) (out : Word) : Bank Word :=
  match q with
  | .idle => match cs with
    | [] => sweepBank base .idle [] [] out
    | c::tail => sweepBank base .idle tail (signedClause c) out
  | .anchor a => returned base q cs out a
  | .tip _ v _ => returned base q cs out v

theorem take_clause (x : Raw2CNF) (base : Bank Word) (q : NumCursor) (cs : List NumClause) (out : Word)
    (sub : cs.Sublist (sourceClauses x)) (live : cursorKeys (keysOf (sourceClauses x)) q)
    (go : q = .idle → cs ≠ []) :
    ∃ t ≤ 1440*(x.word.length+1)+12,
      Exec takeHost (sweepBank base q cs [] out) t (sought base q cs out) := by
  let active := branch (occupied tip) (makeQuery tip) (makeQuery anchor) ++
    invoke HostMachine.machine hostPorts ++ move saved tmp src ++ move tmpB tmp selected
  let idle := push tokens false ++ invoke StableCut.machine cutPorts
  let r := sweepBank base q cs [] out
  cases q with
  | idle =>
    cases cs with
    | nil => exact False.elim (go rfl rfl)
    | cons c cs =>
      let p := StackBlocks.set r tokens [false]
      have first : Exec (push tokens false) r 1 p := push_spec r tokens false
      obtain ⟨s,hs,cut⟩ := StableCut.remove_position [] c cs
      have wiring (i : Fin 6) : portOf cutPorts (cutPorts i) = some i := by fin_cases i <;> rfl
      have h := exe_invoke StableCut.machine cutPorts r (fun _ => keeps) wiring _ cut (by rfl)
      have init : mounted cutPorts r (StableCut.frame 0 (signedStream (c::cs)) [false] [] [] []).stack = p := by
        funext j; fin_cases j <;> rfl
      change Exec _ (mounted cutPorts r (StableCut.frame 0 (signedStream (c::cs)) [false] [] [] []).stack) _ _ at h
      rw [init] at h
      have eq : applyOps keeps (mounted cutPorts r (StableCut.frame 12 (signedStream cs) [] [] [] (signedClause c)).stack) =
          sweepBank base .idle cs (signedClause c) out := by funext j; fin_cases j <;> rfl
      change Exec _ _ _ (applyOps keeps (mounted cutPorts r (StableCut.frame 12 (signedStream cs) [] [] [] (signedClause c)).stack)) at h
      rw [eq] at h
      have test : occupied anchor (tops r) = false := rfl
      have total := exe_no (occupied anchor) active idle test (exe_append first h)
      have cap := (HostMachine.sublist_size sub).trans (source_sizes x).1
      exact ⟨_,by simp only [List.nil_append,List.length_nil,Nat.add_zero] at hs; omega,total⟩
  | anchor a =>
    have ⟨ne,len⟩ := key_source x live
    have get := query_code r anchor (by decide) (by decide) rfl rfl rfl
    have a' : r anchor = a := rfl
    rw [a'] at get
    have make := exe_no (occupied tip) (makeQuery tip) (makeQuery anchor) (r := r) rfl get
    obtain ⟨h,hh,run⟩ := host_tail x base (.anchor a) cs out a sub live
    have test : occupied anchor (tops r) = true := by change a.head?.isSome = true; simpa using ne
    have total := exe_yes (occupied anchor) _ idle test (exe_append make run)
    refine ⟨1+(1+(10*a.length+4)+h)+1,by omega,?_⟩
    simpa only [takeHost,hostTail,List.append_assoc] using total
  | tip a v b =>
    obtain ⟨ha,hv,_⟩ := live
    obtain ⟨an,_⟩ := key_source x ha
    obtain ⟨vn,len⟩ := key_source x hv
    have get := query_code r tip (by decide) (by decide) rfl rfl rfl
    have v' : r tip = v := rfl
    rw [v'] at get
    have tt : occupied tip (tops r) = true := by change v.head?.isSome = true; simpa using vn
    have make := exe_yes (occupied tip) (makeQuery tip) (makeQuery anchor) tt get
    obtain ⟨h,hh,run⟩ := host_tail x base (.tip a v b) cs out v sub hv
    have test : occupied anchor (tops r) = true := by change a.head?.isSome = true; simpa using an
    have total := exe_yes (occupied anchor) _ idle test (exe_append make run)
    refine ⟨1+((1+(10*v.length+4)+1)+h)+1,by omega,?_⟩
    simpa only [takeHost,hostTail,List.append_assoc] using total

#print axioms take_clause
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
