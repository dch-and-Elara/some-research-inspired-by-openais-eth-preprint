import MountedCalls
import RegisterCopy
import ScheduleCharge
namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedStream signedClause)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def anchorWord : NumCursor → Word
  | .idle => []
  | .anchor a | .tip a _ _ => a

def tipWord : NumCursor → Word
  | .tip _ v _ => v
  | _ => []

def sideWord : NumCursor → Word
  | .tip _ _ b => [b]
  | _ => []

/-- The caller owns the raw header registers and the event accumulator.
All temporary registers for a new scheduling iteration start empty. -/
def sweepBank (base : Bank Word) (q : NumCursor) (cs : List NumClause) (chosen out : Word) : Bank Word :=
  ![signedStream cs,base 1,base 2,base 3,base 4,base 5,base 6,base 7,base 8,base 9,base 10,
    anchorWord q,tipWord q,sideWord q,[],[],[],[],[],[],[],[],[],chosen,[],[],[],[],[],[],out,base 31,[],base 33]

private def queryState (r : Bank Word) (ds acc : Word) :=
  StackBlocks.set (StackBlocks.set r other ds) query acc

theorem query_code (r : Bank Word) (id : R) (it : id ≠ tmp) (io : id ≠ other)
    (temp : r tmp = []) (o0 : r other = []) (q0 : r query = []) :
    Exec (makeQuery id) r (10*(r id).length+4) (StackBlocks.set r query (StackLookup.field (r id)).reverse) := by
  let op := push query true ++ moveTop other query
  have encode (ds acc : Word) : Exec (loop (occupied other) op) (queryState r ds acc)
      (4*ds.length+1) (queryState r [] ((ds.flatMap (fun b => [true,b])).reverse++acc)) := by
    induction ds generalizing acc with
    | nil => exact exe_stop _ _ _ rfl
    | cons b ds ih =>
      let s := queryState r (b::ds) acc
      let p := StackBlocks.set s query (true::acc)
      have first : Exec (push query true) s 1 p := push_spec s _ _
      have next := moveTop_spec p other query (by decide) b ds rfl
      have eq : StackBlocks.set (StackBlocks.set p other ds) query (b::p query) =
          queryState r ds (b::true::acc) := by funext j; fin_cases j <;> rfl
      rw [eq] at next
      have h := exe_again (occupied other) op (r := s) rfl (exe_append first next) (ih (b::true::acc))
      simpa [s,List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  have dup := duplicate_spec r id tmp other it io (by decide) temp
  rw [o0,List.append_nil] at dup
  have init : queryState r (r id) [] = StackBlocks.set r other (r id) := by
    funext j
    by_cases eq : j = query
    · subst j; simpa [queryState,StackBlocks.set,Function.update_of_ne,show query ≠ other by decide] using q0.symm
    · simp [queryState,StackBlocks.set,Function.update_of_ne,eq]
  have loopRun := encode (r id) []
  rw [init,List.append_nil] at loopRun
  let payload := ((r id).flatMap (fun b => [true,b])).reverse
  have pushEnd := push_spec (queryState r [] payload) query false
  have fieldForm (w : Word) : StackLookup.field w = w.flatMap (fun b => [true,b])++[false] := by
    induction w with | nil => rfl | cons b w ih => simp [StackLookup.field,ih]
  have fin : StackBlocks.set (queryState r [] payload) query (false::queryState r [] payload query) =
      StackBlocks.set r query (StackLookup.field (r id)).reverse := by
    rw [fieldForm,List.reverse_append]
    funext j
    by_cases jq : j = query
    · subst j; simp [queryState,StackBlocks.set,payload]
    by_cases jo : j = other
    · subst j; simp [queryState,StackBlocks.set,jq,Function.update_of_ne,o0]
    · simp [queryState,StackBlocks.set,jq,jo,Function.update_of_ne]
  rw [fin] at pushEnd
  have h := exe_append (exe_append dup loopRun) pushEnd
  convert h using 1
  omega

def returned (base : Bank Word) (q : NumCursor) (cs : List NumClause) (acc key : Word) : Bank Word :=
  match pluck (containsId key) cs with
  | none => sweepBank base q cs [] acc
  | some (c,rest) => sweepBank base q rest (signedClause c) acc

def hostTail := invoke HostMachine.machine hostPorts ++ move saved tmp src ++ move tmpB tmp selected

/-- Active-cursor search returns to the next physical instruction with
the residual stream and the selected signed clause in their real ports. -/
theorem host_tail (x : Raw2CNF) (base : Bank Word) (q : NumCursor) (cs : List NumClause)
    (acc key : Word) (sub : cs.Sublist (x.clauses.map (List.map recordOf)))
    (used : key ∈ keysOf (x.clauses.map (List.map recordOf))) :
    let r := sweepBank base q cs [] acc
    ∃ t ≤ 1412*(x.word.length+1)+6,
      Exec hostTail (StackBlocks.set r query (StackLookup.field key).reverse) t (returned base q cs acc key) := by
  intro r
  obtain ⟨a,ha,run⟩ := physical_host_call x key cs r sub used
  have start : mounted hostPorts r (HostMachine.start key cs).stack =
      StackBlocks.set r query (StackLookup.field key).reverse := by funext j; fin_cases j <;> rfl
  rw [start] at run
  have size := HostMachine.sublist_size sub
  have full := BodyMachine.signedStream_length x.clauses
  have raw : (x.clauses.flatMap (listWord literalWord)).length ≤ x.word.length := by
    simp only [Raw2CNF.word,listWord,List.length_append]; omega
  have cap : (signedStream cs).length ≤ 2*x.word.length := size.trans (full.trans (Nat.mul_le_mul_left _ raw))
  cases eq : pluck (containsId key) cs with
  | none =>
    let s := mounted hostPorts r (HostMachine.cfg (HostMachine.label 2 13)
      (HostMachine.cut (StableCut.frame 13 (signedStream cs) [] [] [] []).stack)).stack
    have ret : mounted hostPorts r (afterHost key cs).stack = s := by simp [s,afterHost,eq]
    rw [ret] at run
    have one := move_spec s saved tmp src (by decide) (by decide) (by decide) (by rfl)
    let a' := StackBlocks.set (StackBlocks.set s saved []) src (s saved++s src)
    have two := move_spec a' tmpB tmp selected (by decide) (by decide) (by decide) (by rfl)
    have fin : StackBlocks.set (StackBlocks.set a' tmpB []) selected (a' tmpB++a' selected) = r := by
      funext j; fin_cases j <;> first | rfl | exact List.append_nil _
    rw [fin] at two
    simp only [returned,eq]
    have h := exe_append (exe_append run one) two
    refine ⟨_,?_,h⟩
    change a+(6*(signedStream cs).length+2)+(6*0+2) ≤ _
    omega
  | some pair =>
    obtain ⟨c,rest⟩ := pair
    let s := mounted hostPorts r (HostMachine.cfg (HostMachine.label 2 12)
      (HostMachine.cut (StableCut.frame 12 (signedStream rest) [] [] [] (signedClause c)).stack)).stack
    have ret : mounted hostPorts r (afterHost key cs).stack = s := by simp [s,afterHost,eq]
    rw [ret] at run
    have one := move_spec s saved tmp src (by decide) (by decide) (by decide) (by rfl)
    let a' := StackBlocks.set (StackBlocks.set s saved []) src (s saved++s src)
    have two := move_spec a' tmpB tmp selected (by decide) (by decide) (by decide) (by rfl)
    have fin : StackBlocks.set (StackBlocks.set a' tmpB []) selected (a' tmpB++a' selected) =
        sweepBank base q rest (signedClause c) acc := by
      funext j; fin_cases j <;> first | rfl | exact List.append_nil _
    rw [fin] at two
    have z := ((pluck_some eq).2.flatMap_right signedClause).length_eq
    change (signedStream cs).length = (signedClause c++signedStream rest).length at z
    rw [List.length_append] at z
    simp only [returned,eq]
    refine ⟨_,?_,exe_append (exe_append run one) two⟩
    change a+(6*(signedStream rest).length+2)+(6*(signedClause c).length+2) ≤ _
    omega

#print axioms query_code
#print axioms host_tail
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
