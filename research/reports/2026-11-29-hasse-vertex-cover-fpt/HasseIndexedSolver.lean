import HasseIndexedCell

/-! The remaining routines receive actual digits and unary tags.
Both consume those operands and leave the requested word on a. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

structure IndexedPrograms where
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
        SystemTables.IndexedAtCell entry rhs (ordinaryBudget.time I) (rightBudget.time I)
          (width I - 1) l D m P s d z

noncomputable def IndexedPrograms.scalars (p : IndexedPrograms) : ScalarPrograms where
  entry := SystemTables.withIndices SystemTables.readBoth p.entry
  rhs := SystemTables.withIndices SystemTables.readRight p.rhs
  ordinaryBudget := SystemTables.indexBudget.combine p.ordinaryBudget
  rightBudget := (SystemTables.indexBudget.combine Dot.rowBudget).combine p.rightBudget
  run := by
    intro I j hj hv ho t ht rest out r D m P s reach l hp d z hd hz
    have a := p.run I j hj hv ho t ht rest out r D m P s reach l hp d z hd hz
    have frame := reach.layout (by
      intro dim A k q v seeded
      cases seeded
      exact rootBankFrame I j t rest out)
    have data := sampleData_of_reach I j t rest out reach
    have hi := SystemTables.high_of_reach I j t rest out reach
    have free := rankFree I j t rest out reach
    let h := (Exec.core I).length
    have hm : HasseFixedCoreCount.bound (Points.order I j) ≤ 2*h+2 := by
      unfold HasseFixedCoreCount.bound
      exact le_of_eq (by rw [show (Points.order I j).length = h from Points.pick_length I j])
    obtain ⟨_,_,ready⟩ := sampleFrameReady I j t ht rest out reach
    have hs : (List.ofFn m).sum ≤ Dot.sizeCap h := by
      rw [List.sum_ofFn]
      exact (Nat.le_add_right _ _).trans ready.copies
    exact a.scalars frame data hi free hm (Nat.le_of_succ_le ready.dim) hs hz

noncomputable def IndexedPrograms.seeded (p : IndexedPrograms) : SeededSolver := p.scalars.seeded

noncomputable def IndexedPrograms.evaluation (p : IndexedPrograms) :
    Points.EvalStageBounded Bus loop layout lag (.work .wd) (.work .out) :=
  p.scalars.evaluation

theorem headline_of_indexed (p : IndexedPrograms) : HasseCoverCountingFPT :=
  headline_of_scalars p.scalars

end HasseCounting.Stack.SampleSweep
