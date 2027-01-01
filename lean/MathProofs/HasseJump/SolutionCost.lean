import MathProofs.HasseJump.SolutionCheck

/-! # Charging both existing producers, including both searches

The time bound is for producing the pair. Running the independent
checks on an arbitrary received pair is a separate computation.
-/

namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param

theorem solution_time (M : CostModel) :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs solution time ∧
      ∀ P, time P ≤ C * ((Q (universeIndex (treewidth (HasseAdj P.code.rel))) + 1) *
        (P.code.N + 1))^E := by
  obtain ⟨u,A,i,left,hu⟩ := jumpResult_time M
  obtain ⟨v,B,j,right,hv⟩ := decompose_time M
  refine ⟨fun P => u P + v P,A+B,i+j,M.pair left right,fun P => ?_⟩
  let b := (Q (universeIndex (treewidth (HasseAdj P.code.rel))) + 1) * (P.code.N + 1)
  have pos : 0 < b := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  change u P + v P ≤ (A+B)*b^(i+j)
  rw [add_mul]
  exact Nat.add_le_add
    ((hu P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_right i j))))
    ((hv P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_left j i))))

theorem solution_bound (M : CostModel) :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs solution time ∧
      ∀ P,
        let w := treewidth (HasseAdj P.code.rel)
        time P ≤ C * ((w+2)^(73*(w+1)) * (P.code.N+1))^E := by
  obtain ⟨time,C,E,run,bound⟩ := solution_time M
  exact ⟨time,C,E,run,fun P => (bound P).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (width_factor _)) _))⟩

theorem fpt_solution (M : CostModel) : FPTComputable M jumpProblem solution := by
  obtain ⟨time,C,E,run,bound⟩ := solution_time M
  refine ⟨time,run,fun t => C * (Q (universeIndex t) + 1)^E,E,fun P => ?_⟩
  simpa only [jumpProblem,mul_pow,Nat.mul_assoc] using bound P

end HasseJump.Frontier.Transfer.Traversal
