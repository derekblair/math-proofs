import HasseScalarRecords
import HasseRecordSolver
import HasseRowDot

/-! Supply two fixed scalar programs for reachable frames. Construct the
paired entry program and its uniform budget from these two programs. -/
namespace HasseCounting.Stack.SampleSweep
open Reg HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep CoMoMSquareSystem
  CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace SystemTables

def pairFactor (h : ℕ) := markCost (4*h+2) (types (2*h)) + 11

theorem pairFactor_prim : Nat.Primrec pairFactor := by
  unfold pairFactor markCost keepCost compareCost rankCost offsetScanCost digitCost testCost
    Layout.mulUCost types
  have ident : Nat.Primrec (fun x => x) := Nat.Primrec.id
  with_reducible repeat' first
    | exact Nat.Primrec.const _
    | exact ident
    | apply plus
    | apply HasseCounting.times
    | apply power

theorem markCost_mono {M r M' r' : ℕ} (hm : M ≤ M') (hr : r ≤ r') :
    markCost M r ≤ markCost M' r' := by
  unfold markCost keepCost compareCost rankCost offsetScanCost digitCost testCost Layout.mulUCost
  gcongr <;> omega

theorem pairFactor_mono : Monotone pairFactor := by
  intro i j le
  unfold pairFactor
  apply Nat.add_le_add_right
  apply markCost_mono
  · omega
  · unfold types
    gcongr

noncomputable def pairBudget (a b : LocalBudget) : LocalBudget :=
  (a.combine b).combine (LocalBudget.quadratic pairFactor pairFactor_prim pairFactor_mono)

theorem pair_bound {M r h : ℕ} (hm : M ≤ 4*h+2) (hr : r ≤ types (2*h))
    (w a b : ℕ) : pairCost M r (w+1) a b ≤ a+b + pairFactor h*(w+2)^2 := by
  have hmark := markCost_mono hm hr
  have bound (m : ℕ) : m + 5*(w+1)+6 ≤ (m+11)*(w+2)^2 := by poly_le
  have := bound (markCost (4*h+2) (types (2*h)))
  unfold pairCost pairFactor
  omega

variable {M r w l : ℕ} {D : Fin M → Alphabet (r+1) → ℚ} {m : Fin M → ℕ}
  {P : Alphabet (r+1) → ℤ} {s : Store Reg} {d : Fin M → Alphabet r → ℤ}
  {zeta : Fin M → ℤ}

def ScalarsAtCell (entry rhs : Flow Reg) (c₁ c₂ w l : ℕ) (D : Fin M → Alphabet (r+1) → ℚ)
    (m : Fin M → ℕ) (P : Alphabet (r+1) → ℤ) (s : Store Reg)
    (d : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ) : Prop :=
  let N := subTarget P
  let F := levelCell D m N
  let v := scalarStore s m D P w
  ∀ i t, i+t+1 = l → ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M → ∀ k : Fin M,
    let rows := (rowIndex M r ((Nat.zero_le k.val).trans_lt k.isLt)).symm
    let cols := (columnIndex M r).symm
    let x := fun q : Unknown (Alphabet r) (Fin M) => F i q.2.val q.1
    let u := visitCell (atLevel v (w+1) F i t) (w+1) (F (i+1)) j k
    ScalarStep entry rhs c₁ c₂ w u (fun q p => FrameSolve.entry d m (cols p) (rows q))
      (fun q => FrameSolve.scaled m zeta N i x (rows q))

theorem ScalarsAtCell.records {entry rhs : Flow Reg} {c₁ c₂ h : ℕ}
    (a : ScalarsAtCell entry rhs c₁ c₂ w l D m P s d zeta)
    (frame : BankFrame w m P s) (hi : High s 40) (free : s (work 31) = [])
    (hm : M ≤ 4*h+2) (hr : r ≤ types (2*h)) :
    RecordsAtCell (emitPair entry rhs) (c₁+c₂ + pairFactor h*(w+2)^2) w l D m P s d zeta := by
  unfold RecordsAtCell
  dsimp only
  intro i t hit j hj ok k
  let N := subTarget P
  let F := levelCell D m N
  let idx : Unknown (Alphabet r) (Fin M) := (k,⟨roundOffset M r j,by simpa using ok⟩)
  let rows := (rowIndex M r ((Nat.zero_le k.val).trans_lt k.isLt)).symm
  let cols := (columnIndex M r).symm
  let x := fun q : Unknown (Alphabet r) (Fin M) => F i q.2.val q.1
  let A := fun q p => FrameSolve.entry d m (cols p) (rows q)
  let R := fun q => FrameSolve.scaled m zeta N i x (rows q)
  let B := fun q p => if cols p = idx then R q else A q p
  have scratch := visit_scratch D frame hi F i t j k
  have ready := visit_ready (frame.afterScalar D).sweep (w+1) F i t j k
  have run := ScalarStep.records j hj ok k ready scratch free rfl rfl (a i t hit j hj ok k)
  refine ⟨order M r,rows,cols,extendTable A,extendTable B,⟨extendTable_val A,?_⟩,?_⟩
  · intro q p
    rw [extendTable_val,extendTable_val]
  · intro p hp q hq c e xs ys
    exact (run p hp q hq c e xs ys).mono (pair_bound hm hr w c₁ c₂)

end SystemTables

structure ScalarPrograms where
  entry : Flow Reg
  rhs : Flow Reg
  ordinaryBudget : LocalBudget
  rightBudget : LocalBudget
  run : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
    ∀ t ∈ Reader.retained I, ∀ rest out r D m P s,
      BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s →
      ∀ l : ℕ, P (active (Alphabet r)) = ↑(l+1 : ℕ) →
      ∀ (d : Slot (Points.order I j) → Alphabet r → ℤ) (z : Slot (Points.order I j) → ℤ),
        (∀ k a, D k (.inl a) = d k a) → (∀ k, D k (active (Alphabet r)) = z k) →
        SystemTables.ScalarsAtCell entry rhs (ordinaryBudget.time I) (rightBudget.time I)
          (width I - 1) l D m P s d z

noncomputable def ScalarPrograms.records (p : ScalarPrograms) : RecordProgram where
  entry := SystemTables.emitPair p.entry p.rhs
  budget := SystemTables.pairBudget p.ordinaryBudget p.rightBudget
  run := by
    intro I j hj hv ho t ht rest out r D m P s reach l hp d z hd hz
    have a := p.run I j hj hv ho t ht rest out r D m P s reach l hp d z hd hz
    have frame := reach.layout (by
      intro dim A k q v seeded
      cases seeded
      exact rootBankFrame I j t rest out)
    have hi := SystemTables.high_of_reach I j t rest out reach
    have free := rankFree I j t rest out reach
    let h := (Exec.core I).length
    have hm : HasseFixedCoreCount.bound (Points.order I j) ≤ 4*h+2 := by
      unfold HasseFixedCoreCount.bound
      rw [show (Points.order I j).length = h from Points.pick_length I j]
      omega
    obtain ⟨_,_,ready⟩ := sampleFrameReady I j t ht rest out reach
    exact a.records frame hi free hm (Nat.le_of_succ_le ready.dim)

noncomputable def ScalarPrograms.seeded (p : ScalarPrograms) : SeededSolver := p.records.seeded

noncomputable def ScalarPrograms.evaluation (p : ScalarPrograms) :
    Points.EvalStageBounded Bus loop layout lag (.work .wd) (.work .out) :=
  p.records.evaluation

theorem headline_of_scalars (p : ScalarPrograms) : HasseCoverCountingFPT :=
  headline_of_records p.records

end HasseCounting.Stack.SampleSweep
