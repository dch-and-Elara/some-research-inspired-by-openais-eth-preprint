import GateFramingPins
import DensePhysicalCopy
import DenseCollectKeys
namespace WidthPaper.FinalHard.RawTableau.Framing
open Paper7.WordSimulation WidthPaper.Emitter WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.Normalize WidthPaper.ReadTwo WidthPaper.ReductionComplete.StackWire
open RawTableau.CounterStack RawTableau.PhysicalFields RawTableau.GateFields
set_option autoImplicit false

/-- The prefix bank can contain false and true; count its length but restore
every bit by copying it before charging the scan. Both scratch banks end empty. -/
def addLength {k : Nat} (a dest tmp buf : Bank k) : Block k :=
  (copyForward a tmp buf).seq (countInto tmp [dest])
theorem addLength_runs {k : Nat} (a dest tmp buf : Bank k) (s : Store k)
    (atmp : a≠tmp) (abuf : a≠buf) (tb : tmp≠buf) (dt : dest≠tmp)
    (te : s tmp=[]) (be : s buf=[]) :
    (addLength a dest tmp buf).Run s (9*(s a).length+3) (put s dest (marks (s a).length ++ s dest)) := by
  have p := copyForward_runs a tmp buf atmp abuf tb s be
  simp only [te,List.append_nil] at p
  have q := countInto_run tmp [dest] (put s tmp (s a))
  have out : counted tmp [dest] (put s tmp (s a))=put s dest (marks (s a).length++s dest) := by
    funext i
    by_cases e : i=tmp
    · subst i; simp [counted,put,dt.symm,te]
    · by_cases h : i=dest
      · subst i; simp [counted,put,dt]
      · simp [counted,put,e,h]
  rw [out,put_here] at q
  have clock : (6*(s a).length+2)+(3*(s a).length+1)=9*(s a).length+3 := by omega
  exact clock ▸ seq_run p q

inductive Part where | one | width | gates | prefixSize deriving DecidableEq
abbrev Hact := Part × Fin 3
def hd (i : Fin 3) : Bank 12 := ⟨9+i.val,by have:=i.isLt;omega⟩
def amount (w m L : Nat) : Part → Nat | .one=>1 | .width=>w | .gates=>m | .prefixSize=>L
def paid (a : Hact) : Block 12 := match a.1 with
  | .one => changeOne (hd a.2) (.push true)
  | .width => copyAdd 5 (hd a.2) 13
  | .gates => copyAdd 6 (hd a.2) 13
  | .prefixSize => addLength 12 (hd a.2) 1 13
def written (w m L : Nat) (a : Hact) (s : Store 12) : Store 12 :=
  put s (hd a.2) (marks (amount w m L a.1)++s (hd a.2))
def Ready (s : Store 12) (w m : Nat) (xs : Word) : Prop :=
  s 5=marks w ∧ s 6=marks m ∧ s 12=xs ∧ s 1=[] ∧ s 13=[]
theorem change_ready (s : Store 12) (w m : Nat) (xs : Word) (a : Hact) (h : Ready s w m xs) :
    Ready (written w m xs.length a s) w m xs := by
  rcases a with ⟨q,i⟩; fin_cases i <;> simpa [Ready,written,hd,put] using h

theorem paid_runs (s : Store 12) (w m : Nat) (xs : Word) (a : Hact) (h : Ready s w m xs) :
    ∃ t ≤ 10*(w+m+xs.length)+3, (paid a).Run s t (written w m xs.length a s) := by
  rcases h with ⟨hw,hm,hk,tmp,buf⟩
  rcases a with ⟨p,i⟩
  have di (q : Bank 12) (hq : q=1 ∨ q=5 ∨ q=6 ∨ q=13) : q≠hd i ∧ hd i≠q := by
    fin_cases i <;> rcases hq with rfl|rfl|rfl|rfl <;> decide
  cases p with
  | one =>
    exact ⟨2,by omega,changeOne_run _ _ _⟩
  | width =>
    exact ⟨_,by omega,copyAdd_run (di 5 (by simp)).1 (by decide) (di 13 (by simp)).2 s w hw buf⟩
  | gates =>
    exact ⟨_,by omega,copyAdd_run (di 6 (by simp)).1 (by decide) (di 13 (by simp)).2 s m hm buf⟩
  | prefixSize =>
    have r := addLength_runs (12 : Bank 12) (hd i) 1 13 s (by decide) (by decide)
      (by decide) (di 1 (by simp)).2 tmp buf
    rw [hk] at r
    exact ⟨_,by omega,r⟩

def headerScript : List Hact :=
  [(.width,0),(.gates,0),(.one,0),
   (.gates,1),(.gates,1),(.gates,1),(.gates,1),(.one,1),(.one,1),(.prefixSize,1),
   (.width,2),(.gates,2)]
def payAll : List Hact → Block 12 | []=>skip | a::as=>(paid a).seq (payAll as)
def build (w m L : Nat) : List Hact → Store 12 → Store 12
  | [],s=>s
  | a::as,s=>build w m L as (written w m L a s)
theorem payAll_runs (s : Store 12) (w m : Nat) (xs : Word) (as : List Hact) (h : Ready s w m xs) :
    ∃ t ≤ as.length*(10*(w+m+xs.length)+3)+1, (payAll as).Run s t (build w m xs.length as s) := by
  induction as generalizing s with
  | nil => exact ⟨1,by simp,skip_run s⟩
  | cons a as ih =>
    obtain ⟨t,ht,p⟩ := paid_runs s w m xs a h
    obtain ⟨u,hu,q⟩ := ih _ (change_ready s w m xs a h)
    exact ⟨t+u,by simp only [List.length_cons,Nat.add_mul,one_mul];omega,seq_run p q⟩

def headerState (s : Store 12) (w m L : Nat) : Store 12 :=
  put (put (put s 9 (marks (w+m+1))) 10 (marks (4*m+2+L))) 11 (marks (w+m))

theorem header_built (s : Store 12) (w m L : Nat) (a : s 9=[]) (b : s 10=[]) (c : s 11=[]) :
    build w m L headerScript s = headerState s w m L := by
  funext i
  by_cases i9 : i=9 <;> by_cases i10 : i=10 <;> by_cases i11 : i=11 <;>
    simp_all [build,headerScript,written,hd,amount,headerState,put,marks_concat,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
      show 4*m=m+m+m+m by omega]

def headerFields (w m L : Nat) : List Field :=
  [natField (w+m+1),natField (4*m+2+L)]++oneFields (w+m) false

def hargs : List (Arg 12) :=
  [.live 9,.live 10,.fixed (natField 1),.fixed (.bit false),.live 11]
def hval (w m L : Nat) : Bank 12 → Nat := fun i =>
  if i=9 then w+m+1 else if i=10 then 4*m+2+L else w+m
def hcap (w m L : Nat) := 4*(w+m+L+1)+2
theorem h_emit (s : Store 12) (w m L : Nat) :
    ∃ t ≤ 5*(unitCost (hcap w m L))+1,
      (emitAll 8 hargs).Run (twoStores (headerState s w m L) PhysicalFields.blank) t
      (twoStores (put (headerState s w m L) 8 ((fieldsWire (headerFields w m L)).reverse++s 8))
        PhysicalFields.blank) := by
  let hs := headerState s w m L
  let f := hval w m L
  have ok (p : Arg 12) (h : p∈hargs) : ready 8 f hs p := by
    simp only [hargs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [ready,hs,headerState,f,hval,put]
  obtain ⟨t,ht,r⟩ := emitAll_runs 8 f hs hargs ok
  have E : hargs.map (value f) = headerFields w m L := by simp [hargs,value,f,hval,headerFields,oneFields]
  have h8 : hs 8=s 8 := by simp [hs,headerState,put]
  rw [E,h8] at r
  refine ⟨t,?_,r⟩
  have n1 : w+m+1≤hcap w m L := by unfold hcap;omega
  have n2 : 4*m+2+L≤hcap w m L := by unfold hcap;omega
  have n3 : w+m≤hcap w m L := by unfold hcap;omega
  have a := unitCost_mono n1;have b := unitCost_mono n2;have c := unitCost_mono n3
  have fieldSize : (natField 1).wire.length≤10 := by decide
  have hbit : (Field.bit false).wire.length=2 := rfl
  simp [hargs,f,hval,bound,hbit] at ht
  unfold unitCost at a b c ⊢
  omega

end WidthPaper.FinalHard.RawTableau.Framing
