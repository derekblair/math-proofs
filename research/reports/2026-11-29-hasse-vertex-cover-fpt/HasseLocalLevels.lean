import HasseBankClock
import HasseLevelSolver

/-! The depth budget and branch multiplier are constructed here. A local
plan need only bound the work after the level-zero table has been filled. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

structure LocalLevels where
  prepare : Flow Reg
  kernel : Flow Reg
  close : Flow Reg
  budget : LocalBudget
  plan : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
    ∀ t ∈ Reader.retained I, ∀ rest out r D m P s,
      BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s →
      0 < P (active (Alphabet r)) →
      LevelPlan prepare kernel close (width I - 1) D m P s (budget.time I)

noncomputable def LocalLevels.positive (p : LocalLevels) : PositiveSolver := by
  let b := p.budget
  apply positiveOfLevels p.prepare p.kernel p.close b.recursiveTime b.recursiveFactor
    (max 3 b.degree) b.recursiveFactor_prim b.recursive_bound
  intro I j hj hv ho t ht rest out
  let h := (Exec.core I).length
  have len : (Points.order I j).length = h := Points.pick_length I j
  refine ⟨bankClock h (b.base I),bankClock_mono _ _,?_,?_⟩
  · rw [len]
    exact le_rfl
  intro r D m P s reach pos
  obtain ⟨q,_,ready⟩ := sampleFrameReady I j t ht rest out reach
  have dim := ready.dim
  have copies := ready.copies
  have hm : HasseFixedCoreCount.bound (Points.order I j) ≤ 4*h+2 := by
    unfold HasseFixedCoreCount.bound
    rw [len]
    omega
  have hs : (List.ofFn m).sum ≤ 4*h+2 + types (2*h) := by
    rw [List.sum_ofFn]
    exact (Nat.le_add_right _ _).trans copies
  refine ⟨b.time I,?_,p.plan I j hj hv ho t ht rest out r D m P s reach pos⟩
  exact bankClock_step hm hs (Nat.le_of_succ_le dim)
    (by unfold LocalBudget.base; omega) (by unfold LocalBudget.base; omega)
    (by unfold LocalBudget.base; omega)

noncomputable def LocalLevels.seeded (p : LocalLevels) : SeededSolver :=
  p.positive.complete.complete

noncomputable def LocalLevels.evaluation (p : LocalLevels) :
    Points.EvalStageBounded Bus loop layout lag (.work .wd) (.work .out) :=
  bounded p.seeded.complete.complete.programs

theorem headline_of_localLevels (p : LocalLevels) : HasseCoverCountingFPT :=
  headline_of_seeded p.seeded

end HasseCounting.Stack.SampleSweep
