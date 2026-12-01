import SignedCompactSlots
import SignedHostBagCount
import SignedTickAfter
import SignedPhysicalEdgeCount

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

private def countBagsCarry {d : Nat} (tape dst : Bank d) : Block (d+16) :=
  (countBagsAfter tape).seq (extractScratch (k:=14) 14 9 dst)

private def countCarryCost (bs : List (List Nat)) (N : Nat) : Nat :=
  callBound 14 (9*(bagTable bs).length+3+(9*N+44)*(bs.map List.length).sum+8*bs.length+1)

private theorem countBagsCarry_runs {d : Nat} (s : Store d) (tape dst : Bank d)
    (bs : List (List Nat)) (N : Nat)
    (input : s tape=(bagTable bs).reverse) (fit : ∀ b ∈ bs, ∀ v ∈ b, v  ≤  N) :
    ∃ t ≤ countCarryCost bs N,
      (countBagsCarry tape dst).Run (twoStores s (emptyStore 14)) t
        (twoStores (put s dst (marks bs.length++s dst)) (emptyStore 14)) := by
  obtain ⟨t,ht,T⟩ := countBagsAfter_runs s tape bs N input fit
  let q := countingBagStore [] bs.length (bs.any (fun b => decide (0 ∈ b)))
  let K := 9*(bagTable bs).length+3+(9*N+44)*(bs.map List.length).sum+8*bs.length+1
  have b : boundedStore q K := fun i => (right_growth T i).trans ht
  obtain ⟨u,hu,S⟩ := extractScratch_runs (k:=14) 14 9 dst (by decide) s q rfl K b
  rw [show q 14=marks bs.length from rfl] at S
  exact ⟨t+u,by change _  ≤  55*K+19; omega,Block.seq_run T S⟩

private def placeBagsCount (A : Block 46) : Block 118 := liftBlock (firstBanks 46 70) A
private def placeHorizon (A : Block 62) : Block 118 := liftBlock (firstBanks 62 54) A

private theorem padBagsCount (s : Store 30) :
    @twoStores 46 70 (twoStores s (emptyStore 14)) (emptyStore 70)=
      twoStores s (emptyStore 86) := by
  funext j
  by_cases a : j.val<32
  · have b : j.val<48 := by omega
    simp [twoStores,a,b]
  · by_cases b : j.val<48 <;> simp [twoStores,a,b,emptyStore]

private theorem padHorizon (s : Store 30) :
    @twoStores 62 54 (twoStores s (emptyStore 30)) (emptyStore 54)=
      twoStores s (emptyStore 86) := by
  funext j
  by_cases a : j.val<32
  · have b : j.val<64 := by omega
    simp [twoStores,a,b]
  · by_cases b : j.val<64 <;> simp [twoStores,a,b,emptyStore]

private theorem placeBagsCount_runs {A : Block 46} {s q : Store 30} {t : Nat}
    (h : A.Run (twoStores s (emptyStore 14)) t (twoStores q (emptyStore 14))) :
    (placeBagsCount A).Run (twoStores s (emptyStore 86)) t (twoStores q (emptyStore 86)) := by
  have R := lift_first_run (emptyStore 70) h
  rw [padBagsCount,padBagsCount] at R
  exact R

private theorem placeHorizon_runs {A : Block 62} {s q : Store 30} {t : Nat}
    (h : A.Run (twoStores s (emptyStore 30)) t (twoStores q (emptyStore 30))) :
    (placeHorizon A).Run (twoStores s (emptyStore 86)) t (twoStores q (emptyStore 86)) := by
  have R := lift_first_run (emptyStore 54) h
  rw [padHorizon,padHorizon] at R
  exact R

def copyWithIncrement {d : Nat} (src dst tmp : Bank d) (k : Nat) : Block d :=
  (copyForward src dst tmp).seq (pushMarks dst k)

theorem copyWithIncrement_runs {d : Nat} (s : Store d) (src dst tmp : Bank d) (i k : Nat)
    (ds : src ≠ dst) (st : src ≠ tmp) (dt : dst ≠ tmp)
    (read : s src=marks i) (blank : s dst=[]) (scratch : s tmp=[]) :
    (copyWithIncrement src dst tmp k).Run s (6*i+2+(2*k+1)) (put s dst (marks (i+k))) := by
  have A := copyForward_runs src dst tmp ds st dt s scratch
  rw [read,blank,marks_len,List.append_nil] at A
  let q := put s dst (marks i)
  have B := pushMarks_run dst k q
  rw [show q dst=marks i from put_here ..,marks_concat,Nat.add_comm k i,
    show put q dst (marks (i+k))=put s dst (marks (i+k)) from put_again ..] at B
  exact Block.seq_run A B

private def smallClockInit : Block 30 :=
  (copyWithIncrement 5 6 9 2).seq
    ((copyWithIncrement 4 7 9 1).seq ((copyForward 4 12 9).seq (copyForward 5 29 9)))

def clockSmallState (s : Store 30) (M NB : Nat) : Store 30 :=
  put (put (put (put s 6 (marks (M+2))) 7 (marks (NB+1))) 12 (marks NB)) 29 (marks M)

private theorem smallClockInit_runs (s : Store 30) (M NB : Nat)
    (rM : s 5=marks M) (rNB : s 4=marks NB)
    (b6 : s 6=[]) (b7 : s 7=[]) (b12 : s 12=[]) (b29 : s 29=[]) (b9 : s 9=[]) :
    smallClockInit.Run s ((6*M+2+5)+((6*NB+2+3)+((6*NB+2)+(6*M+2)))) (clockSmallState s M NB) := by
  let a := put s 6 (marks (M+2))
  let b := put a 7 (marks (NB+1))
  let c := put b 12 (marks NB)
  have sa (i : Bank 30) (h : i ≠ 6) : a i=s i := put_other _ h _
  have sb (i : Bank 30) (h : i ≠ 7) (h' : i ≠ 6) : b i=s i := (put_other _ h _).trans (sa i h')
  have sc (i : Bank 30) (h : i ≠ 12) (h' : i ≠ 7) (h'' : i ≠ 6) : c i=s i :=
    (put_other _ h _).trans (sb i h' h'')
  have A := copyWithIncrement_runs s 5 6 9 M 2 (by decide) (by decide) (by decide) rM b6 b9
  have B := copyWithIncrement_runs a 4 7 9 NB 1 (by decide) (by decide) (by decide)
    ((sa 4 (by decide)).trans rNB) ((sa 7 (by decide)).trans b7) ((sa 9 (by decide)).trans b9)
  have C := copyForward_runs (4 : Bank 30) 12 9 (by decide) (by decide) (by decide)
    b ((sb 9 (by decide) (by decide)).trans b9)
  rw [show b 4=marks NB from (sb 4 (by decide) (by decide)).trans rNB,
    show b 12=[] from (sb 12 (by decide) (by decide)).trans b12,marks_len,List.append_nil] at C
  have D := copyForward_runs (5 : Bank 30) 29 9 (by decide) (by decide) (by decide)
    c ((sc 9 (by decide) (by decide) (by decide)).trans b9)
  rw [show c 5=marks M from (sc 5 (by decide) (by decide) (by decide)).trans rM,
    show c 29=[] from (sc 29 (by decide) (by decide) (by decide)).trans b29,marks_len,List.append_nil] at D
  exact Block.seq_run A (Block.seq_run B (Block.seq_run C D))

def prepareCompactDimensions : Block 118 :=
  (placeCompact26 (deadlineAfter (d:=30) 1 31 31 5)).seq
    ((placeBagsCount (countBagsCarry (d:=30) 0 8)).seq
      ((placeCompactLocal smallClockInit).seq
        (placeHorizon (tickAfter (d:=30) 8 6 31 7 31 10))))

def compactDimensions (s : Store 30) (M NB T : Nat) : Store 30 :=
  put (clockSmallState (put (put s 5 (marks M)) 8 (marks T)) M NB) 10
    (marks (T*(M+2)*(NB+1)))

def compactDimensionsCost (bs : List (List Nat)) (edgeBytes M NB T N U : Nat) : Nat :=
  deadlineAfterBudget edgeBytes M 0 0 U+countCarryCost bs N+
    (6*M+2+5+6*NB+2+3+6*NB+2+6*M+2)+tickAfterBudget T (M+2) 0 (NB+1) 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
/-- No clock or horizon is given to the program. Its actual old-edge
and bag tapes are counted, then the clock widths and horizon physically
formed, retaining the existing protected tapes and input size. -/
theorem prepareCompactDimensions_runs (s : Store 30) (old : PathInstance) (path : old.ValidPath)
    (NB U : Nat) (cap : old.n ≤ U)
    (bags : s 0=(bagTable (numericBags old)).reverse)
    (edges : s 1=(positiveRowsWire (scheduledEdges old path)).reverse) (rNB : s 4=marks NB)
    (blank : ∀ j ∈ ([5,6,7,8,9,10,12,29,31] : List (Bank 30)), s j=[]) :
    let E := oldSorted old path
    let M := E.length
    let T := old.bags.length
    ∃ t ≤ compactDimensionsCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length M NB T old.n U,
      prepareCompactDimensions.Run (twoStores s (emptyStore 86)) t
        (twoStores (compactDimensions s M NB T) (emptyStore 86)) := by
  dsimp only
  let E := oldSorted old path
  let M := E.length
  let T := old.bags.length
  let p := put s 5 (marks M)
  let q := put p 8 (marks T)
  let r := clockSmallState q M NB
  have b31 : s 31=[] := blank 31 (by decide)
  have b5 : s 5=[] := blank 5 (by decide)
  have sched : (scheduledEdges old path).length=M := List.length_map _
  obtain ⟨a,ha,A⟩ := physicalEdgeCount_runs s 1 31 5 (scheduledEdges old path) 0 U edges b31
    (bareEdgeIds_fit E U cap) (Nat.zero_le _)
  rw [sched,b5,List.append_nil] at A
  rw [sched] at ha
  have pk (i : Bank 30) (h : i ≠ 5) : p i=s i := put_other _ h _
  have qk (i : Bank 30) (h : i ≠ 8) (h' : i ≠ 5) : q i=s i := (put_other _ h _).trans (pk i h')
  obtain ⟨b,hb,B⟩ := countBagsCarry_runs p 0 8 (numericBags old) old.n
    ((pk 0 (by decide)).trans bags) (numericBags_fit old old.n le_rfl)
  have bagLen : (numericBags old).length=T := List.length_map _
  rw [bagLen,show p 8=[] from (pk 8 (by decide)).trans (blank 8 (by decide)),List.append_nil] at B
  have C := smallClockInit_runs q M NB ((put_other _ (by decide) _).trans (put_here ..))
    ((qk 4 (by decide) (by decide)).trans rNB)
    ((qk 6 (by decide) (by decide)).trans (blank 6 (by decide)))
    ((qk 7 (by decide) (by decide)).trans (blank 7 (by decide)))
    ((qk 12 (by decide) (by decide)).trans (blank 12 (by decide)))
    ((qk 29 (by decide) (by decide)).trans (blank 29 (by decide)))
    ((qk 9 (by decide) (by decide)).trans (blank 9 (by decide)))
  have rk (i : Bank 30) (ha : i ≠ 6) (hb : i ≠ 7) (hc : i ≠ 12) (hd : i ≠ 29) : r i=q i :=
    (put_other _ hd _).trans ((put_other _ hc _).trans ((put_other _ hb _).trans (put_other _ ha _)))
  have r8 : r 8=marks T := (rk 8 (by decide) (by decide) (by decide) (by decide)).trans (put_here ..)
  have r6 : r 6=marks (M+2) := (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans
    ((put_other _ (by decide) _).trans (put_here ..)))
  have r7 : r 7=marks (NB+1) := (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans (put_here ..))
  have r31 : r 31=[] := (rk 31 (by decide) (by decide) (by decide) (by decide)).trans
    ((qk 31 (by decide) (by decide)).trans b31)
  obtain ⟨c,hc,D⟩ := tickAfter_runs r 8 6 31 7 31 10 T (M+2) 0 (NB+1) 0 r8 r6 r31 r7 r31
  have out : r 10=[] := (rk 10 (by decide) (by decide) (by decide) (by decide)).trans
    ((qk 10 (by decide) (by decide)).trans (blank 10 (by decide)))
  rw [out,List.append_nil,show tickValue T (M+2) 0 (NB+1) 0=T*(M+2)*(NB+1) by
    simp [tickValue]] at D
  have run := Block.seq_run (placeCompact26_runs A) (Block.seq_run (placeBagsCount_runs B)
    (Block.seq_run (placeCompactLocal_runs C) (placeHorizon_runs D)))
  refine ⟨a+(b+(((6*M+2+5)+((6*NB+2+3)+((6*NB+2)+(6*M+2))))+c)),?_,run⟩
  change _  ≤  deadlineAfterBudget (positiveRowsWire (scheduledEdges old path)).length M 0 0 U+
    countCarryCost (numericBags old) old.n+(6*M+2+5+6*NB+2+3+6*NB+2+6*M+2)+tickAfterBudget T (M+2) 0 (NB+1) 0
  omega

#print axioms prepareCompactDimensions_runs
end WidthPaper.ReductionComplete.Normalize
