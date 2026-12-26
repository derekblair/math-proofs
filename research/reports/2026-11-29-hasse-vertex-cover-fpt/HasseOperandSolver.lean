import HasseOperandTime

/-! Interface to the two missing arithmetic programs. Both are single
finite flows, independent of the input, dimension, slot and level. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

structure OperandPrograms where
  cell : Flow Reg
  dot : Flow Reg
  budget : LocalBudget
  run : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
    ∀ t ∈ Reader.retained I, ∀ rest out r D m P s,
      BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s →
      ∀ l : ℕ, P (active (Alphabet r)) = ↑(l+1 : ℕ) →
      ∀ (d : Slot (Points.order I j) → Alphabet r → ℤ) (z : Slot (Points.order I j) → ℤ),
        (∀ k a, D k (.inl a) = d k a) → (∀ k, D k (active (Alphabet r)) = z k) →
        CellAssembly cell (budget.time I) (width I - 1) l D m P s d z ∧
        DotNumerator dot (budget.time I) (width I - 1) l D m P s z

noncomputable def OperandPrograms.levels (a : OperandPrograms) : LocalLevels where
  prepare := prepareLevels
  kernel := .seq a.cell finishCell
  close := closeLevel (.seq a.dot (copyActive .b))
  budget := operandBudget a.budget
  plan := by
    intro I j hj hv ho t ht rest out r D m P s reach pos
    let h := (Exec.core I).length
    have len : (Points.order I j).length = h := Points.pick_length I j
    have hm : HasseFixedCoreCount.bound (Points.order I j) ≤ 4*h+2 := by
      unfold HasseFixedCoreCount.bound
      rw [len]
      omega
    have hk : Fintype.card (Slot (Points.order I j)) ≤ 4*h+2 := by
      rw [Fintype.card_fin]
      exact hm
    have layout := reach.layout (by
      intro d A k q v start
      cases start
      exact rootBankFrame I j t rest out)
    have free := reach.free (by
      intro d A k q v start
      cases start
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩)
    obtain ⟨p,rfl,ready⟩ := sampleFrameReady I j t ht rest out reach
    let l := (p (active (Alphabet r))).toNat - 1
    have hp : p (active (Alphabet r)) = ↑(l+1 : ℕ) := by unfold l; omega
    have hl : l ≤ I.n := (Nat.sub_le _ _).trans (ready.limit _)
    choose entry _size eq using ready.entries
    let d := fun k (i : Alphabet r) => (entry k (.inl i) : ℤ)
    let z := fun k => (entry k (active (Alphabet r)) : ℤ)
    have hd : ∀ k i, D k (.inl i) = d k i := by
      intro k i
      simp only [d,Int.cast_natCast]
      exact eq _ _
    have hz : ∀ k, D k (active (Alphabet r)) = z k := by
      intro k
      simp only [z,Int.cast_natCast]
      exact eq _ _
    obtain ⟨cells,last⟩ := a.run I j hj hv ho t ht rest out r D m _ s reach l hp d z hd hz
    exact operandPlan ready hk (sampleWidth_ok h I.n) layout free l hp d z hd hz cells last
      (operandCap_bound hm (Nat.le_of_succ_le ready.dim) (Nat.sub_le _ _) hl)

noncomputable def OperandPrograms.seeded (a : OperandPrograms) : SeededSolver :=
  a.levels.seeded

noncomputable def OperandPrograms.evaluation (a : OperandPrograms) :
    Points.EvalStageBounded Bus loop layout lag (.work .wd) (.work .out) :=
  a.levels.evaluation

theorem headline_of_operands (a : OperandPrograms) : HasseCoverCountingFPT :=
  headline_of_localLevels a.levels

end HasseCounting.Stack.SampleSweep
