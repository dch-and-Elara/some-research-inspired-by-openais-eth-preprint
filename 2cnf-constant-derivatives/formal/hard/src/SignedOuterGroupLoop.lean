import SignedGroupOnce

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift CNFLayout

private abbrev groupsLeft := firstBanks 30 86

def nativeGroupLoop : Block 118 :=
  Block.loop (nonempty (groupsLeft 12)) nativeGroupOnce

def globalGroupStore (s : Store 30) (gs : List (List NumericInterval)) (N B i : Nat) : Store 30 :=
  let xs := (gs.take i).flatten
  fun k => if k=11 then marks i else if k=12 then marks ((N-i)*B) else if k=15 then marks (i*B)
    else if k=20 then (intervalTable xs).reverse++s 20
    else if k=21 then (vertexRecords (tapeEventFields xs)).reverse++s 21
    else if k=22 then marks (2*(i*B))
    else s k

private theorem globalGroupKeep (s : Store 30) (gs : List (List NumericInterval)) (N B i : Nat)
    (k : Bank 30) (b₁ : k≠11) (b₂ : k≠12) (b₃ : k≠15) (b₄ : k≠20) (b₅ : k≠21) (b₆ : k≠22) :
    globalGroupStore s gs N B i k=s k := by
  simp [globalGroupStore,b₁,b₂,b₃,b₄,b₅,b₆]

private theorem scheduleGroups_take_succ {N L T : Nat} (W : Walk (Fin N) L T) (v : Fin N) :
    ((scheduleGroups W).take (v.val+1)).flatten =
      ((scheduleGroups W).take v.val).flatten++originalGroupIntervals W v := by
  have len : v.val<(scheduleGroups W).length := by
    simpa only [scheduleGroups,List.length_map,List.length_finRange] using v.isLt
  rw [List.take_succ_eq_append_getElem len]
  have eq : (scheduleGroups W)[v.val]=originalGroupIntervals W v := by
    unfold scheduleGroups
    rw [List.getElem_map,List.getElem_finRange]
    apply congrArg (originalGroupIntervals W)
    exact Fin.ext rfl
  rw [eq]
  simp

private theorem completedGroup (s : Store 30) {N L T : Nat} (W : Walk (Fin N) L T) (v : Fin N) :
    let i := v.val
    let B := L+1
    let p := globalGroupStore s (scheduleGroups W) N B i
    let q := groupPrefixStore p (originalGroupIntervals W v) (2*(i*B)) (i*B) ((N-i)*B) B
    put q 11 (marks (i+1))=globalGroupStore s (scheduleGroups W) N B (i+1) := by
  dsimp only
  let i := v.val
  let B := L+1
  let G := scheduleGroups W
  let x := (G.take i).flatten
  let g := originalGroupIntervals W v
  let r := globalGroupStore s G N B i
  have pref : (G.take (i+1)).flatten=x++g := scheduleGroups_take_succ W v
  have full : g.take B=g := List.take_of_length_le (by simp [g,B,originalGroupIntervals])
  have rem : (N-i)*B-B=(N-(i+1))*B := by
    have n : N-i=(N-(i+1))+1 := by have := v.isLt; dsimp only [i]; omega
    rw [n,Nat.succ_mul]
    omega
  have id : i*B+B=(i+1)*B := (Nat.succ_mul i B).symm
  have count : 2*(i*B)+2*B=2*((i+1)*B) :=
    (Nat.mul_add 2 (i*B) B).symm.trans (congrArg (Nat.mul 2) id)
  have intTape : (intervalTable (g.take B)).reverse++r 20 =
      (intervalTable ((G.take (i+1)).flatten)).reverse++s 20 := by
    rw [full,pref]
    change (intervalTable g).reverse++((intervalTable x).reverse++s 20)=_
    simp only [intervalTable,List.flatMap_append,List.reverse_append,List.append_assoc]
  have eventTape : (vertexRecords (tapeEventFields (g.take B))).reverse++r 21 =
      (vertexRecords (tapeEventFields ((G.take (i+1)).flatten))).reverse++s 21 := by
    rw [full,pref]
    change (vertexRecords (tapeEventFields g)).reverse++((vertexRecords (tapeEventFields x)).reverse++s 21)=_
    simp only [tapeEventFields,List.flatMap_append,vertexRecords,scalarStream,List.map_append,
      List.reverse_append,List.append_assoc]
  funext k
  fin_cases k <;> simp [groupPrefixStore,globalGroupStore,put,i,B,rem,id,count]
  · exact intTape
  · exact eventTape

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5500000 in
/-- Outer traversal stops on the actual global copy fuel. There is no
preloaded old vertex count in the executable, and each body consumes one
complete B-copy group with the corresponding live vertex index. -/
theorem nativeGroupLoop_runs (s : Store 30) (old : PathInstance) (path : old.ValidPath)
    (unit : old.UnitFree) {L S Δ : Nat}
    (hS : 2 ≤ S) (fit : ∀ v, degree (oldSorted old path) v ≤ Δ) (size : L+1=block S Δ)
    (src : CompactInputs s old path L S)
    (blank : ∀ j ∈ ([9,13,14,16,17,18,19,27] : List (Bank 30)), s j=[])
    (cap rowBound groupBound : Nat)
    (clockCap : ∀ (v : Fin old.n) (q : Store 30) (slot : Bank 30) (j : Fin (L+1)),
      CompactInputs q old path L S → q 11=marks v.val → q slot=marks j.val →
      compactEnterBudget q slot old path (L+1) v.val j.val (deadline hS fit size v j)  ≤  cap)
    (capRow : ∀ (v : Fin old.n) (j : Fin (L+1)),
        intervalBoundCost cap j.val (L+1) (closeTick (L:=L) (compactHosts old path unit) v).val+
          intervalBytesCost (timedIntervalRow (timedWalk hS fit size (compactHosts old path unit)) ⟨v,j⟩)
            (old.bags.length*((oldSorted old path).length+2)*(old.n*(L+1)+1))  ≤  rowBound)
    (capGroup : ∀ (v : Fin old.n) (q : Store 30), CompactInputs q old path L S →
      q 28=s 28 → q 11=marks v.val →
      groupOnceCost (groupClosingCost q old path L v.val) rowBound (L+1)
        (closeTick (L:=L) (compactHosts old path unit) v).val  ≤  groupBound) :
    let W := timedWalk hS fit size (compactHosts old path unit)
    let G := scheduleGroups W
    let state := fun i => twoStores (globalGroupStore s G old.n (L+1) i) (emptyStore 86)
    ∃ t  ≤  (groupBound+1)*old.n+1, nativeGroupLoop.Run (state 0) t (state old.n) := by
  dsimp only
  let W := timedWalk hS fit size (compactHosts old path unit)
  let G := scheduleGroups W
  let B := L+1
  let state := fun i => twoStores (globalGroupStore s G old.n B i) (emptyStore 86)
  have R (k : Nat) (inN : k  ≤  old.n) : ∃ time  ≤  (groupBound+1)*k+1,
      nativeGroupLoop.Run (state (old.n-k)) time (state old.n) := by
    induction k with
    | zero =>
      have off : nonempty (groupsLeft 12) (tops (state (old.n-0))) = false := by
        rw [read_nonempty]
        change ((twoStores (globalGroupStore s G old.n B (old.n-0)) (emptyStore 86)
          (groupsLeft 12)).head?).isSome=false
        rw [twoStores_left]
        simp [globalGroupStore,marks]
      exact ⟨1,by simp,by simpa only [Nat.sub_zero,nativeGroupLoop] using
        (Block.loop_done (B:=nativeGroupOnce) off)⟩
    | succ k ih =>
      let i := old.n-(k+1)
      have advance : i+1=old.n-k := by dsimp only [i]; omega
      have iN : i<old.n := by dsimp only [i]; omega
      let v : Fin old.n := ⟨i,iN⟩
      let remain := (old.n-i)*B
      let p := globalGroupStore s G old.n B i
      have before : B ≤ remain := by
        have pos : 1 ≤ old.n-i := by omega
        calc
          B = 1*B := (Nat.one_mul B).symm
          _ ≤ remain := Nat.mul_le_mul_right B pos
      have keep (k : Bank 30) (b₁ : k≠11) (b₂ : k≠12) (b₃ : k≠15) (b₄ : k≠20) (b₅ : k≠21)
          (b₆ : k≠22) : p k=s k := globalGroupKeep s G old.n B i k b₁ b₂ b₃ b₄ b₅ b₆
      have inp : CompactInputs p old path L S := src.keep (fun j h => by
        have binary (z : Bank 30) (a : (7 : Nat)<z.val) : j≠z := by
          intro eq
          exact (Nat.not_lt_of_ge h) (eq.symm ▸ a)
        apply keep <;> apply binary <;> decide)
      have fmt (j : Bank 30) (h : j ∈ ([9,13,14,16,17,18,19,27] : List (Bank 30))) : p j=[] := by
        have data := blank j h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact data
      obtain ⟨a,ha,A⟩ := nativeGroupOnce_runs p old path unit hS fit size v inp
        rfl (2*(i*B)) remain before rfl rfl rfl fmt cap rowBound (clockCap v) (capRow v)
      have check : p 28=s 28 := rfl
      have hA := ha.trans (capGroup v p inp check rfl)
      have e : put (groupPrefixStore p (originalGroupIntervals W v) (2*(i*B)) (i*B) remain B)
          11 (marks (i+1))=globalGroupStore s G old.n B (i+1) :=
        completedGroup s W v
      change nativeGroupOnce.Run (state i) a
        (twoStores (put (groupPrefixStore p (originalGroupIntervals W v)
          (2*(i*B)) (i*B) remain B) 11 (marks (i+1))) (emptyStore 86)) at A
      rw [e,advance] at A
      obtain ⟨b,hb,B'⟩ := ih (Nat.le_of_succ_le inN)
      have on : nonempty (groupsLeft 12) (tops (state i))=true := by
        have read : state i (groupsLeft 12)=marks remain := (twoStores_left ..).trans rfl
        rw [read_nonempty,read]
        have Bpos : 0 < B := Nat.succ_pos L
        have nz : remain≠0 := by omega
        obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero nz
        rw [h]; rfl
      have out := Block.loop_step on A B'
      refine ⟨a+b+1,?_,out⟩
      rw [Nat.mul_succ]
      omega
  obtain ⟨t,ht,U⟩ := R old.n le_rfl
  rw [Nat.sub_self] at U
  exact ⟨t,ht,U⟩

#print axioms nativeGroupLoop_runs
end WidthPaper.ReductionComplete.Normalize
