import ClauseProgram
import SeekClause

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedStream signedClause)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def laneEq (l : Option NumLiteral) (w : Word) := l.toList.map (fun k => k.2 == w)

def withLanes (base : Bank Word) (q : NumCursor) (rest : List NumClause) (acc : Word)
    (l r : Option NumLiteral) (flags : Bool) : Bank Word :=
  ![signedStream rest,base 1,base 2,base 3,base 4,base 5,base 6,base 7,base 8,base 9,base 10,
    anchorWord q,tipWord q,sideWord q,laneKey l,laneKey r,laneSign l,laneSign r,
    (if flags then laneEq l (anchorWord q) else []),(if flags then laneEq l (tipWord q) else []),
    (if flags then laneEq r (anchorWord q) else []),(if flags then laneEq r (tipWord q) else []),
    [],[],[],[],[],[],[],[],acc,base 31,[],base 33]

def startHost : NumCursor → NumClause → NumCursor
  | .idle,l::_ => .anchor l.2
  | q,_ => q

def startBytes : NumCursor → NumClause → Word → Word
  | .idle,_::_,acc => false::acc
  | _,_,acc => acc

private theorem filled_eq (base : Bank Word) (q : NumCursor) (rest : List NumClause) (c : NumClause) (acc : Word) :
    filled (sweepBank base q rest (signedClause c) acc) c =
      withLanes base q rest acc c.head? c[1]? false := by
  funext j; fin_cases j <;> rfl

private theorem classify_eq (base : Bank Word) (q : NumCursor) (rest : List NumClause) (acc : Word)
    (l r : Option NumLiteral) :
    classified true (classified false (withLanes base q rest acc l r false)) = withLanes base q rest acc l r true := by
  funext j
  cases l <;> cases r <;> fin_cases j <;> rfl

theorem class_shape (base : Bank Word) (q : NumCursor) (rest : List NumClause) (c : NumClause) (acc : Word)
    (active : q ≠ .idle → anchorWord q ≠ []) :
    afterClass (filled (sweepBank base q rest (signedClause c) acc) c) =
      withLanes base (startHost q c) rest (startBytes q c acc) c.head? c[1]? true := by
  unfold afterClass
  rw [filled_eq,← classify_eq]
  apply congrArg (fun s => classified true (classified false s))
  cases q with
  | idle =>
    cases c with
    | nil => rfl
    | cons l ls =>
      let s := withLanes base .idle rest acc (some l) (l::ls)[1]? false
      change StackBlocks.set (StackBlocks.set s anchor (l.2++[])) events (false::acc) = _
      rw [List.append_nil]
      funext j
      fin_cases j <;> rfl
  | anchor a =>
    have ne := active (by simp)
    change a ≠ [] at ne
    have t : ∀ (l r : Option NumLiteral),
        (tops (withLanes base (.anchor a) rest acc l r false) anchor).isNone = false := by
      intro l r
      change a.head?.isNone = false
      simpa using ne
    simp only [openAnchor,LinearBlock.cond,LinearBlock.nop,t,Bool.false_and,Bool.false_eq_true,if_false]
    cases c <;> rfl
  | tip a v b =>
    have ne := active (by simp)
    change a ≠ [] at ne
    have t : ∀ (l r : Option NumLiteral),
        (tops (withLanes base (.tip a v b) rest acc l r false) anchor).isNone = false := by
      intro l r
      change a.head?.isNone = false
      simpa using ne
    simp only [openAnchor,LinearBlock.cond,LinearBlock.nop,t,Bool.false_and,Bool.false_eq_true,if_false]
    cases c <;> rfl

#print axioms class_shape
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
