import ReadChosen
import CursorHost
namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedField signedClause)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def decodePair := readLiteral leftId leftSign ++ readLiteral rightId rightSign ++ pop selected
def laneKey (l : Option NumLiteral) := (l.map Prod.snd).getD []
def laneSign (l : Option NumLiteral) := l.toList.map Prod.fst

def filled (r : Bank Word) (c : NumClause) :=
  StackBlocks.set (StackBlocks.set (StackBlocks.set (StackBlocks.set (StackBlocks.set r selected [])
    leftId (laneKey c.head?)) rightId (laneKey c[1]?)) leftSign (laneSign c.head?)) rightSign (laneSign c[1]?)

private theorem skipLiteral (r : Bank Word) (id sg : R) (endBit : one selected (tops r) = false) :
    Exec (readLiteral id sg) r 1 r := exe_no _ _ _ endBit (exe_nil r)

theorem decode_pair (r : Bank Word) (c : NumClause) (arity : c.length ≤ 2)
    (data : r selected = signedClause c) (t0 : r tmp = [])
    (ids : r leftId = [] ∧ r rightId = []) (signs : r leftSign = [] ∧ r rightSign = []) :
    ∃ t ≤ 8*(signedClause c).length+8, Exec decodePair r t (filled r c) := by
  obtain ⟨id₁,id₂⟩ := ids
  obtain ⟨sg₁,sg₂⟩ := signs
  have size (w : Word) : (StackLookup.field w).length = 2*w.length+1 := by
    induction w with | nil => rfl | cons b w ih => simp [StackLookup.field,ih]; omega
  obtain _ | ⟨l,_ | ⟨m,_ | ⟨_,_⟩⟩⟩ := c
  · have bit : one selected (tops r) = false := by rw [one,tops,data]; rfl
    have last := pop_spec r selected
    rw [data] at last
    have e : StackBlocks.set r selected (signedClause []).tail = filled r [] := by
      funext j
      by_cases h : j = leftId ∨ j = rightId ∨ j = leftSign ∨ j = rightSign
      · rcases h with h|h|h|h <;> subst j <;> simp [filled,StackBlocks.set,laneKey,laneSign,
          id₁,id₂,sg₁,sg₂,leftId,rightId,leftSign,rightSign,selected] at *
      · push_neg at h
        simp [filled,StackBlocks.set,Function.update_of_ne,h.1,h.2.1,h.2.2.1,h.2.2.2,signedClause]
    rw [e] at last
    exact ⟨3,by decide,exe_append (exe_append (skipLiteral r _ _ bit) (skipLiteral r _ _ bit)) last⟩
  · have h := read_signed r leftId leftSign (by decide) (by decide) (by decide) (by decide) (by decide)
      l [false] (by simpa [signedClause] using data) t0
    rw [id₁,sg₁,List.append_nil] at h
    let s := StackBlocks.set (StackBlocks.set (StackBlocks.set r selected [false]) leftSign [l.1]) leftId l.2
    have skip := skipLiteral s rightId rightSign rfl
    have last := pop_spec s selected
    have eq : StackBlocks.set s selected (s selected).tail = filled r [l] := by
      funext j
      fin_cases j <;> first | rfl | exact id₂ | exact sg₂
    rw [eq] at last
    exact ⟨_,by simp [signedClause,signedField,size]; omega,exe_append (exe_append h skip) last⟩
  · let tail := signedField m++[false]
    have h := read_signed r leftId leftSign (by decide) (by decide) (by decide) (by decide) (by decide)
      l tail (by simpa [signedClause,tail,List.append_assoc] using data) t0
    rw [id₁,sg₁,List.append_nil] at h
    let s := StackBlocks.set (StackBlocks.set (StackBlocks.set r selected tail) leftSign [l.1]) leftId l.2
    have h' := read_signed s rightId rightSign (by decide) (by decide) (by decide) (by decide) (by decide) m [false] rfl t0
    have sId : s rightId = [] := id₂
    have sSg : s rightSign = [] := sg₂
    rw [sId,sSg,List.append_nil] at h'
    let f := StackBlocks.set (StackBlocks.set (StackBlocks.set s selected [false]) rightSign [m.1]) rightId m.2
    have last := pop_spec f selected
    have eq : StackBlocks.set f selected (f selected).tail = filled r [l,m] := by funext j; fin_cases j <;> rfl
    rw [eq] at last
    exact ⟨_,by simp [signedClause,signedField,size]; omega,exe_append (exe_append h h') last⟩
  · simp at arity

#print axioms decode_pair
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
