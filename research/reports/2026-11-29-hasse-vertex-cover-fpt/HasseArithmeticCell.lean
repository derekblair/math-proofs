import HasseWriterClock
import HasseCellSupport
import HasseClockCutoff

/-! Price a successor bank without evaluating any of its coefficients.
The only determinant value used by the clock comes from the ordinary
system. Its sign matters because the machine divides signed words. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep
  CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

variable {M r h t w R B n u : ℕ} {m : Fin M → ℕ} {D : Fin M → Alphabet (r+1) → ℚ}
  {p : Alphabet (r+1) →₀ ℤ} {s : Store Reg}

namespace SystemTables

def baseDet (r h t : ℕ) (m : Fin M → ℕ) (pos : 0 < M) :=
  let d := order M r
  Det.psum d (extendTable (ordinaryTable r h t m pos)) (d^d)

theorem baseDet_eq (r h t : ℕ) (m : Fin M → ℕ) (pos : 0 < M) :
    baseDet r h t m pos =
      (Matrix.of fun a b => FrameSolve.entry (coefficients M r h t) m b
        (((columnIndex M r).trans (rowIndex M r pos).symm) a)).det := by
  let cols := (columnIndex M r).symm
  let rows := (rowIndex M r pos).symm
  let e := cols.symm.trans rows
  let C : Matrix _ _ ℤ := Matrix.of fun a b => FrameSolve.entry (coefficients M r h t) m b (e a)
  let A := extendTable (ordinaryTable r h t m pos)
  have orig : (Matrix.of fun a b : Fin (order M r) => A a b) = C.submatrix cols cols := by
    ext a b
    simp [A,extendTable_val,ordinaryTable,C,e,cols,rows]
  dsimp only [baseDet]
  rw [Det.psum_det,orig,Matrix.det_submatrix_equiv_self]
  rfl

def supportBit (M : ℕ) (N : Alphabet r → ℤ) (j : ℕ) : ℤ :=
  if ∀ b, (roundOffset M r j b : ℤ) ≤ N b then 1 else 0

/-- Neither the old bank nor the substituted column is a clock input. -/
def arithmeticCells (w h t : ℕ) (m : Fin M → ℕ) (N : Alphabet r → ℤ) : CellTicks M :=
  fun i _ j k =>
    let pos := (Nat.zero_le k.val).trans_lt k.isLt
    writerTicks w h r i j m k +
      (finishTicks (order M r) w i + cramerTicks w (baseDet r h t m pos) (supportBit M N j))

private theorem within_limit {flow : Flow Reg} {s a b : Store Reg} {cost limit : ℕ}
    (run : Runs flow s a cost) (bound : RunsLE flow s b limit) : cost ≤ limit := by
  obtain ⟨k,le,other⟩ := bound
  have eq := Replay.flowTrial_cutoff run (FinishClock.snapshot_eq s) limit
  rw [Replay.flowTrial_cutoff other (FinishClock.snapshot_eq s),ite_eq_left le] at eq
  by_contra bad
  rw [ite_eq_right bad] at eq
  contradiction

theorem cell_arithmetic (ready : Ready R B n (r+1) D m p) (hk : Fintype.card (Fin M) ≤ B)
    (room : SampleWidth R B n w u) (frame : BankFrame w m (⇑p) s)
    (data : SampleData h t w D s) (ht : 0 < t) (high : High s 40) (cp : CellPorts s)
    (hm : M ≤ 2*h+2) (i left j : ℕ) (hi : i+1 ≤ n)
    (hj : j < (M+1)^r) (ok : deg (roundOffset M r j) ≤ M) (k : Fin M)
    {limit : ℕ} {out : Store Reg} :
    let N := subTarget (⇑p)
    let v := scalarStore s m D p w
    let F := levelCell D m N
    let cell := visitCell (atLevel v (w+1) F i left) (w+1) (F (i+1)) j k
    RunsLE (produce pairedFlow) cell out limit →
    FinishClock.cellTimes (produce pairedFlow) limit w v F i left j k =
      arithmeticCells w h t m N i left j k := by
  intro N v F cell bound
  let pos := (Nat.zero_le k.val).trans_lt k.isLt
  let idx : Unknown (Alphabet r) (Fin M) := (k,⟨roundOffset M r j,by simpa using ok⟩)
  have hw : bitBudget R B n + n ≤ w := (Nat.le_add_right _ _).trans room.room
  obtain ⟨_,valid,run⟩ := writer_exact frame data high cp hm i left j (by omega) hj ok k
  have size : 0 < order M r := (Nat.zero_le _).trans_lt ((columnIndex M r) idx).isLt
  have scratch : Scratch cell w i := visit_scratch D frame high F i left j k
  have operands := valid.operands cell (w+1)
  have hd : ∀ a b, D a (.inl b) = coefficients M r h t a b :=
    fun a b => data.columns a (.inl b)
  have hz : ∀ a, D a (active (Alphabet r)) = activeEntries M r h t a :=
    fun a => data.columns a (active (Alphabet r))
  have price := (orderedDivide_exact ((columnIndex M r).trans (rowIndex M r pos).symm)
    room ready hk i hi idx _ _ hd hz cell scratch.cell).2
  have nz : F (i+1) (roundOffset M r j) k ≠ 0 ↔
      ∀ b, (roundOffset M r j b : ℤ) ≤ N b :=
    levelCell_support ready (data.positive ht) (i+1) hi idx
  rw [FinishClock.cellTimes,FinishClock.observe_eq run (within_limit run bound),
    afterTables_prepared scratch size,operands]
  erw [price]
  rw [arithmeticCells,baseDet_eq]
  refine congrArg₂ Nat.add rfl (congrArg₂ Nat.add rfl ?_)
  change cramerTicks w _ (F (i+1) (roundOffset M r j) k) = _
  by_cases fits : ∀ b, (roundOffset M r j b : ℤ) ≤ N b
  · simp [cramerTicks,supportBit,fits,nz.mpr fits]
  · have zero := not_ne_iff.mp (mt nz.mp fits)
    simp [cramerTicks,supportBit,fits,zero]

end SystemTables

namespace Clock

def arithmeticFinish (w h t l : ℕ) (m : Fin M → ℕ) (N : Alphabet r → ℤ) :=
  prepareLevelTicks w l +
    (levelTicks r (w+1) (SystemTables.arithmeticCells w h t m N) 0 l +
      (Dot.ticks w h r m + (7*w+13) +
        (finishCellTicks w false false + releaseTicks M r (w+1) l)))

theorem finish_arithmetic (I : Input) (j : ℕ) (hj : j < Loop.rounds I)
    (hv : Loop.valid I j = true) (ho : Points.order I j ≠ List.nil)
    (t : ℕ) (ht : t ∈ Reader.retained I) (rest : List ℕ) (out : List Bool)
    {r D m P s}
    (reach : BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s)
    (pos : 0 < P (active (Alphabet r))) :
    finishTicks (width I - 1) (pairedRecords.tables.budget.time I) D m P s =
      arithmeticFinish (width I - 1) (Exec.core I).length t
        ((P (active (Alphabet r))).toNat - 1) m (subTarget P) := by
  let h := (Exec.core I).length
  have hk : Fintype.card (Slot (Points.order I j)) ≤ 4*h+2 := by
    rw [Fintype.card_fin]
    unfold HasseFixedCoreCount.bound
    rw [show (Points.order I j).length = h from Points.pick_length I j]
    omega
  have layout := reach.layout (by
    intro d A k q v seed
    cases seed
    exact rootBankFrame I j t rest out)
  have data := sampleData_of_reach I j t rest out reach
  obtain ⟨p,rfl,ready⟩ := sampleFrameReady I j t ht rest out reach
  let l := (p (active (Alphabet r))).toNat - 1
  have hp : p (active (Alphabet r)) = ↑(l+1 : ℕ) := by unfold l; omega
  let d := fun (k : Slot (Points.order I j)) (i : Alphabet r) =>
    sampleEntry h t k.val (Exec.number r i).val
  let z := fun (k : Slot (Points.order I j)) => sampleEntry h t k.val r
  have hd : ∀ k i, D k (.inl i) = d k i := fun k i => data.columns k (.inl i)
  have hz : ∀ k, D k (active (Alphabet r)) = z k := fun k => data.columns k (active (Alphabet r))
  have cells := pairedRecords.tables.run I j hj hv ho t ht rest out
    r D m _ s reach l hp d z hd hz
  have hm : HasseFixedCoreCount.bound (Points.order I j) ≤ 2*h+2 := by
    unfold HasseFixedCoreCount.bound
    exact le_of_eq (by rw [show (Points.order I j).length = h from Points.pick_length I j])
  have hl := ready.limit (active (Alphabet r))
  rw [hp,Int.toNat_natCast] at hl
  have high := SystemTables.high_of_reach I j t rest out reach
  have cp := SystemTables.cellPorts_of_reach I j t rest out reach
  simp only [finishTicks,pairedFinishTicks,FinishClock.ticks,arithmeticFinish,
    data.coreSize,length_unary]
  refine congrArg₂ Nat.add rfl (congrArg₂ Nat.add (levelTicks_congr 0 l ?_) rfl)
  intro i left _ hit a ha ok k
  rw [Nat.zero_add] at hit
  obtain ⟨_,_,_,_,_,_,run⟩ := cells i left hit a ha ok k
  exact SystemTables.cell_arithmetic ready hk (sampleWidth_ok h I.n) layout data
    (Reader.kept_pos ht) high cp hm i left a (by omega) ha ok k run

end Clock
end HasseCounting.Stack.SampleSweep
