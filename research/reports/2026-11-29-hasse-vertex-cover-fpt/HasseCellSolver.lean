import HasseOperandSolver
import HasseDotTime

/-! A single bounded cell assembler suffices. The last population
numerator is generated from the frame by Dot.program. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

def LocalBudget.combine (a b : LocalBudget) : LocalBudget where
  time I := a.time I + b.time I
  factor k := a.factor k + b.factor k
  degree := max a.degree b.degree
  prim := plus a.prim b.prim
  bound := by
    intro I k hk
    rw [Nat.add_mul]
    exact Nat.add_le_add (raise (a.bound I k hk) (Nat.succ_pos _) (le_max_left _ _))
      (raise (b.bound I k hk) (Nat.succ_pos _) (le_max_right _ _))

structure CellProgram where
  cell : Flow Reg
  budget : LocalBudget
  run : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
    ∀ t ∈ Reader.retained I, ∀ rest out r D m P s,
      BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s →
      ∀ l : ℕ, P (active (Alphabet r)) = ↑(l+1 : ℕ) →
      ∀ (d : Slot (Points.order I j) → Alphabet r → ℤ) (z : Slot (Points.order I j) → ℤ),
        (∀ k a, D k (.inl a) = d k a) → (∀ k, D k (active (Alphabet r)) = z k) →
        CellAssembly cell (budget.time I) (width I - 1) l D m P s d z

noncomputable def CellProgram.operands (p : CellProgram) : OperandPrograms where
  cell := p.cell
  dot := Dot.program
  budget := p.budget.combine Dot.budget
  run := by
    intro I j hj hv ho t ht rest out r D m P s reach l hp d z hd hz
    constructor
    · unfold CellAssembly
      dsimp only
      intro i left hit j' hj' ok k
      obtain ⟨row,run⟩ := p.run I j hj hv ho t ht rest out r D m P s reach l hp d z hd hz
        i left hit j' hj' ok k
      exact ⟨row,run.mono (Nat.le_add_right _ _)⟩
    · exact RunsLE.mono (Dot.bounded I j t ht rest out reach l z hz) (Nat.le_add_left _ _)

noncomputable def CellProgram.seeded (p : CellProgram) : SeededSolver :=
  p.operands.seeded

noncomputable def CellProgram.evaluation (p : CellProgram) :
    Points.EvalStageBounded Bus loop layout lag (.work .wd) (.work .out) :=
  p.operands.evaluation

theorem headline_of_cells (p : CellProgram) : HasseCoverCountingFPT :=
  headline_of_operands p.operands

end HasseCounting.Stack.SampleSweep
