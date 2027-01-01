import HasseSystemSolver
import HasseRecordTime

/-! The remaining witness emits one pair of words from an indexed
position of the system. No table size, traversal or solve is assumed. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace SystemTables

variable {M r w l : ℕ} {D : Fin M → Alphabet (r+1) → ℚ} {m : Fin M → ℕ}
  {P : Alphabet (r+1) → ℤ} {s : Store Reg} {d : Fin M → Alphabet r → ℤ}
  {zeta : Fin M → ℤ}

def RecordsAtCell (entry : Flow Reg) (cost w l : ℕ) (D : Fin M → Alphabet (r+1) → ℚ)
    (m : Fin M → ℕ) (P : Alphabet (r+1) → ℤ) (s : Store Reg)
    (d : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ) : Prop :=
  let N := subTarget P
  let F := levelCell D m N
  let v := scalarStore s m D P w
  ∀ i t, i+t+1 = l → ∀ j < (M+1)^r, ∀ ok : deg (roundOffset M r j) ≤ M, ∀ k : Fin M,
    let idx : Unknown (Alphabet r) (Fin M) := (k,⟨roundOffset M r j,by simpa using ok⟩)
    let x := fun q : Unknown (Alphabet r) (Fin M) => F i q.2.val q.1
    let u := visitCell (atLevel v (w+1) F i t) (w+1) (F (i+1)) j k
    ∃ (n : ℕ) (rows : Fin n ≃ Row (Alphabet r) (Fin M))
      (cols : Fin n ≃ Unknown (Alphabet r) (Fin M)) (A B : Entries),
      Rows rows cols idx m d zeta N i x A B ∧ RecordStep entry cost n w u A B

theorem RecordsAtCell.tables {entry : Flow Reg} {cost h : ℕ}
    (a : RecordsAtCell entry cost w l D m P s d zeta)
    (frame : BankFrame w m P s) (hi : High s 40)
    (hm : M ≤ 4*h+2) (hr : r ≤ types (2*h)) :
    Assembly (produce entry) (traversalFactor h * (cost+1)) w l D m P s d zeta := by
  unfold Assembly
  dsimp only
  intro i t hit j hj ok k
  obtain ⟨n,rows,cols,A,B,valid,step⟩ := a i t hit j hj ok k
  let F := levelCell D m (subTarget P)
  have scratch := visit_scratch D frame hi F i t j k
  have ready := visit_ready (frame.afterScalar D).sweep (w+1) F i t j k
  have build := produce_runs cols ready scratch.high scratch.cell.temp j rfl step
  exact ⟨n,rows,cols,A,B,valid,build.mono (traversal_bound hm hr (order_le hm hr cols) cost)⟩

end SystemTables

structure RecordProgram where
  entry : Flow Reg
  budget : LocalBudget
  run : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
    ∀ t ∈ Reader.retained I, ∀ rest out r D m P s,
      BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s →
      ∀ l : ℕ, P (active (Alphabet r)) = ↑(l+1 : ℕ) →
      ∀ (d : Slot (Points.order I j) → Alphabet r → ℤ) (z : Slot (Points.order I j) → ℤ),
        (∀ k a, D k (.inl a) = d k a) → (∀ k, D k (active (Alphabet r)) = z k) →
        SystemTables.RecordsAtCell entry (budget.time I) (width I - 1) l D m P s d z

noncomputable def RecordProgram.tables (p : RecordProgram) : TableProgram where
  produce := SystemTables.produce p.entry
  budget := SystemTables.traversalBudget p.budget
  run := by
    intro I j hj hv ho t ht rest out r D m P s reach l hp d z hd hz
    have a := p.run I j hj hv ho t ht rest out r D m P s reach l hp d z hd hz
    have frame := reach.layout (by
      intro dim A k q v seeded
      cases seeded
      exact rootBankFrame I j t rest out)
    have hi := SystemTables.high_of_reach I j t rest out reach
    let h := (Exec.core I).length
    have hm : HasseFixedCoreCount.bound (Points.order I j) ≤ 4*h+2 := by
      unfold HasseFixedCoreCount.bound
      rw [show (Points.order I j).length = h from Points.pick_length I j]
      omega
    obtain ⟨_,_,ready⟩ := sampleFrameReady I j t ht rest out reach
    exact a.tables frame hi hm (Nat.le_of_succ_le ready.dim)

noncomputable def RecordProgram.seeded (p : RecordProgram) : SeededSolver := p.tables.seeded

noncomputable def RecordProgram.evaluation (p : RecordProgram) :
    Points.EvalStageBounded Bus loop layout lag (.work .wd) (.work .out) :=
  p.tables.evaluation

theorem headline_of_records (p : RecordProgram) : HasseCoverCountingFPT :=
  headline_of_tables p.tables

end HasseCounting.Stack.SampleSweep
