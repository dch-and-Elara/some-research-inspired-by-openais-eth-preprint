import LinearBlocks
import DecodePair

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks LinearBlock
local infixl:53 " ◇> " => LinearBlock.seq
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def openAnchor : LinearBlock :=
  LinearBlock.cond (fun t => (t anchor).isNone && (t leftSign).isSome)
    (copyReg leftId anchor (by decide) (by decide) (by decide) ◇> writeEvent 0) nop

def selectFresh : LinearBlock :=
  LinearBlock.cond (freshLit leftSign leftAnchor leftTip) (copyReg leftId fresh (by decide) (by decide) (by decide))
    (LinearBlock.cond (freshLit rightSign rightAnchor rightTip) (copyReg rightId fresh (by decide) (by decide) (by decide)) nop)

def emitFresh : LinearBlock :=
  LinearBlock.cond (occupied fresh) (LinearBlock.cond (fun t => freshSlot t == 2) (writeEvent 2) (writeEvent 1)) nop

def retireTip : LinearBlock :=
  LinearBlock.cond (occupied tip) (LinearBlock.cond (one side) (writeEvent 5) (writeEvent 4)) nop

def updateSide : LinearBlock :=
  LinearBlock.cond (occupied fresh)
    (action (fun t => writes [(other,.push (freshSlot t == 2))]) (by intro; rfl) ◇>
     wipe side (by decide) ◇>
     action (fun t => writes [(other,.pop),(side,.push ((t other).getD false))]) (by intro; rfl))
    (wipe side (by decide))

def clearLanes : LinearBlock :=
  wipe leftId (by decide) ◇> wipe rightId (by decide) ◇> wipe leftSign (by decide) ◇> wipe rightSign (by decide) ◇>
    wipe leftAnchor (by decide) ◇> wipe leftTip (by decide) ◇> wipe rightAnchor (by decide) ◇> wipe rightTip (by decide)

def clauseTail : LinearBlock :=
  selectFresh ◇> emitFresh ◇> writeTable ◇> retireTip ◇> updateSide ◇> wipe tip (by decide) ◇>
    moveReg fresh tip (by decide) (by decide) (by decide) ◇> clearLanes

def afterClass (r : Bank Word) := classified true (classified false (openAnchor.eval r))
def evalClause (r : Bank Word) (c : NumClause) := clauseTail.eval (afterClass (filled r c))
def clauseFactor := (25+openAnchor.factor+5*68+1)*(clauseTail.factor+1)*(openAnchor.factor+1)*32

theorem production_clause_code : processClause =
    decodePair ++ openAnchor.code ++
      (classify leftId leftSign leftAnchor leftTip ++ classify rightId rightSign rightAnchor rightTip) ++ clauseTail.code := by
  simp only [processClause,decodePair,openAnchor,clauseTail,selectFresh,emitFresh,writeTable,writeEvent,retireTip,
    updateSide,clearLanes,emitBySide,copyReg,wipe,LinearBlock.cond,nop,moveReg,action,LinearBlock.seq,List.append_assoc]
  rfl

private theorem open_clean (r : Bank Word) (j : R) (ne : j ≠ anchor) (nev : j ≠ events) :
    openAnchor.eval r j = r j := by
  change (if _ then _ else r) j = r j
  split
  · change Function.update (Function.update r anchor _) events _ j = _
    rw [Function.update_of_ne nev,Function.update_of_ne ne]
  · rfl

private theorem filling_clean (r : Bank Word) (c : NumClause) (j : R)
    (h : j ≠ selected ∧ j ≠ leftId ∧ j ≠ rightId ∧ j ≠ leftSign ∧ j ≠ rightSign) :
    filled r c j = r j := by
  simp [filled,StackBlocks.set,Function.update_of_ne,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

private theorem after_clean (r : Bank Word) (j : R)
    (h : j ≠ leftAnchor ∧ j ≠ leftTip ∧ j ≠ rightAnchor ∧ j ≠ rightTip ∧ j ≠ anchor ∧ j ≠ events) :
    afterClass r j = r j := by
  have safe (right : Bool) (s : Bank Word) : classified right s j = s j := by
    unfold classified
    split
    · rfl
    · cases right <;> simp [anchorFlag,tipFlag,StackBlocks.set,Function.update_of_ne,h.1,h.2.1,h.2.2.1,h.2.2.2.1]
  exact (safe true _).trans ((safe false _).trans (open_clean _ _ h.2.2.2.2.1 h.2.2.2.2.2))

theorem exec_height {code : Code} {r s : Bank Word} {t m : Nat} (h : Exec code r t s) (bd : Bounded r m) :
    Bounded s (m+t) := by
  have h' := h (root_slice code)
  intro j
  have grow {big : Code} {a b v : Nat} {p z : Bank Word} (u : StackBlocks.Path big a p v b z) :
      (z j).length ≤ (p j).length+v := by
    induction u with
    | done => simp
    | @step _ regs _ op _ _ _ _ _ _ _ _ ih =>
      have step : ((op j).apply (regs j)).length ≤ (regs j).length+1 := by
        cases op j <;> cases regs j <;> simp [StackOp.apply]
        omega
      change _ ≤ ((op j).apply (regs j)).length+_ at ih
      omega
  exact (grow h').trans (Nat.add_le_add_right (bd j) _)

/-- Every physical instruction in the complete clause arm, including
eight-row classification, event emission, retirement, and cleanup.
The total time uses one universal factor times the largest entry stack. -/
theorem process_clause (r : Bank Word) (m : Nat) (c : NumClause) (bd : Bounded r m) (arity : c.length ≤ 2)
    (data : r selected = BodyMachine.signedClause c)
    (t0 : r tmp = []) (q0 : r query = []) (o0 : r other = [])
    (ids : r leftId = [] ∧ r rightId = []) (signs : r leftSign = [] ∧ r rightSign = []) :
    ∃ t ≤ clauseFactor*(m+1), Exec processClause r t (evalClause r c) := by
  obtain ⟨a,ha,read⟩ := decode_pair r c arity data t0 ids signs
  have clen : (BodyMachine.signedClause c).length ≤ m := data ▸ bd selected
  let s := filled r c
  have fa : s tmp = [] := (filling_clean r c tmp (by decide)).trans t0
  obtain ⟨b,hb,openRun,tmp'⟩ := openAnchor.runs s (m+a) fa (exec_height read bd)
  let o := openAnchor.eval s
  have qo : o query = [] := (open_clean s query (by decide) (by decide)).trans ((filling_clean r c _ (by decide)).trans q0)
  have oo : o other = [] := (open_clean s other (by decide) (by decide)).trans ((filling_clean r c _ (by decide)).trans o0)
  obtain ⟨d,hd,cl⟩ := classify_pair o tmp' qo oo
  let start := exe_append read openRun
  have bounds := exec_height start bd
  have sum : d ≤ 68*(4*(m+(a+b))+1) := by
    have l := bounds leftId
    have v := bounds rightId
    have an := bounds anchor
    have ti := bounds tip
    change (o leftId).length ≤ m+(a+b) at l
    change (o rightId).length ≤ m+(a+b) at v
    change (o anchor).length ≤ m+(a+b) at an
    change (o tip).length ≤ m+(a+b) at ti
    omega
  have beginRun := exe_append start cl
  have tmpEnd : afterClass s tmp = [] := (after_clean s _ (by decide)).trans fa
  obtain ⟨e,he,tail,_⟩ := clauseTail.runs (afterClass s) _ tmpEnd (exec_height beginRun bd)
  refine ⟨a+b+d+e,?_,?_⟩
  · have ab : a ≤ 8*(m+1) := by omega
    have bm : b ≤ openAnchor.factor*(9*(m+1)) := hb.trans (Nat.mul_le_mul_left _ (by omega))
    have f : openAnchor.factor = 19 := by decide
    rw [f] at bm
    have before : m+(a+b+d)+1 ≤ 60000*(m+1) := by omega
    have tailBound := he.trans (Nat.mul_le_mul_left _ before)
    unfold clauseFactor
    rw [f]
    generalize clauseTail.factor = K at tailBound ⊢
    nlinarith [Nat.zero_le (K*m)]
  · rw [production_clause_code]
    simpa only [List.append_assoc] using exe_append beginRun tail

#print axioms process_clause
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
