import HasseCellSolver
import HasseSystemTime

/-! A single table producer suffices for the positive-frame continuation.
It need not evaluate determinants, perform division or run the final sweep. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace SystemTables

variable {M r w l : ℕ} {D : Fin M → Alphabet (r+1) → ℚ} {m : Fin M → ℕ}
  {P : Alphabet (r+1) → ℤ} {s : Store Reg} {d : Fin M → Alphabet r → ℤ}
  {zeta : Fin M → ℤ}

/-- Both tables must be generated from the store of the visited cell.
The orders and the integer entries are postcondition witnesses. -/
def Assembly (program : Flow Reg) (cost w l : ℕ) (D : Fin M → Alphabet (r+1) → ℚ)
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
      Rows rows cols idx m d zeta N i x A B ∧ RunsLE program u (prepared u n w A B) cost

theorem Assembly.cells {program : Flow Reg} {cost h : ℕ}
    (a : Assembly program cost w l D m P s d zeta)
    (frame : BankFrame w m P s) (hi : High s 40)
    (hm : M ≤ 4*h+2) (hr : r ≤ types (2*h)) (hl : l ≤ w) :
    CellAssembly (.seq program finish) (cost + factor h*(w+2)^2) w l D m P s d zeta := by
  unfold CellAssembly
  dsimp only
  intro i t hit j hj ok k
  obtain ⟨n,rows,cols,A,B,valid,run⟩ := a i t hit j hj ok k
  let idx : Unknown (Alphabet r) (Fin M) := (k,⟨roundOffset M r j,by simpa using ok⟩)
  have pos : 0 < n := (Nat.zero_le _).trans_lt (cols.symm idx).isLt
  have scratch := visit_scratch D frame hi (levelCell D m (subTarget P)) i t j k
  have done := finish_runs scratch pos A B
  refine ⟨cols.symm.trans rows,run.seq ?_⟩
  exact done.congr rfl (valid.operands _ _) (finish_bound (order_le hm hr cols) (by omega))

end SystemTables

structure TableProgram where
  produce : Flow Reg
  budget : LocalBudget
  run : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
    ∀ t ∈ Reader.retained I, ∀ rest out r D m P s,
      BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s →
      ∀ l : ℕ, P (active (Alphabet r)) = ↑(l+1 : ℕ) →
      ∀ (d : Slot (Points.order I j) → Alphabet r → ℤ) (z : Slot (Points.order I j) → ℤ),
        (∀ k a, D k (.inl a) = d k a) → (∀ k, D k (active (Alphabet r)) = z k) →
        SystemTables.Assembly produce (budget.time I) (width I - 1) l D m P s d z

noncomputable def TableProgram.cells (p : TableProgram) : CellProgram where
  cell := .seq p.produce SystemTables.finish
  budget := p.budget.combine SystemTables.budget
  run := by
    intro I j hj hv ho t ht rest out r D m P s reach l hp d z hd hz
    have a := p.run I j hj hv ho t ht rest out r D m P s reach l hp d z hd hz
    have layout := reach.layout (by
      intro dim A k q v seeded
      cases seeded
      exact rootBankFrame I j t rest out)
    have hi := SystemTables.high_of_reach I j t rest out reach
    let h := (Exec.core I).length
    have hm : HasseFixedCoreCount.bound (Points.order I j) ≤ 4*h+2 := by
      unfold HasseFixedCoreCount.bound
      rw [show (Points.order I j).length = h from Points.pick_length I j]
      omega
    obtain ⟨q,rfl,ready⟩ := sampleFrameReady I j t ht rest out reach
    have hl := ready.limit (active (Alphabet r))
    rw [hp,Int.toNat_natCast] at hl
    have hw := activeWidth I
    exact a.cells layout hi hm (Nat.le_of_succ_le ready.dim) (by omega)

noncomputable def TableProgram.seeded (p : TableProgram) : SeededSolver := p.cells.seeded

noncomputable def TableProgram.evaluation (p : TableProgram) :
    Points.EvalStageBounded Bus loop layout lag (.work .wd) (.work .out) :=
  p.cells.evaluation

theorem headline_of_tables (p : TableProgram) : HasseCoverCountingFPT :=
  headline_of_cells p.cells

end HasseCounting.Stack.SampleSweep
