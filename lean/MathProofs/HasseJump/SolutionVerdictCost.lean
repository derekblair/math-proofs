import MathProofs.HasseJump.SolutionVerdict

/-! # The cost of a complete answer on any received message

Use the true treewidth in the bound and the full coded input size, even
when a received guess, vertex, width, list or tape is too large.
-/

namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param

variable (M : CostModel)

private theorem review_bound {A B : Type} [Code A] [Code B]
    {post : (Poset × A) × Solution → B} (finish : PTS M post)
    (f : Poset × A → B) (eq : ∀ x, f x = post (x,solution x.1)) :
    ∃ (time : Poset × A → ℕ) (C E : ℕ), M.Runs f time ∧
      ∀ x,
        let w := treewidth (HasseAdj x.1.code.rel)
        time x ≤ C * ((w+2)^(73*(w+1)) * (csize x + 1))^E := by
  obtain ⟨time,C,E,run,bound⟩ := review_time finish
  exact ⟨time,C,E,M.of_eq run eq,fun x => (bound x).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (width_factor _)) _))⟩

theorem reportBit_time :
    ∃ (time : Poset × BagReport → ℕ) (C E : ℕ),
      M.Runs (fun x : Poset × BagReport => reportBit x.1 x.2) time ∧
      ∀ x,
        let w := treewidth (HasseAdj x.1.code.rel)
        time x ≤ C * ((w+2)^(73*(w+1)) * (csize x + 1))^E := by
  have check : PTS M fun z : (Poset × BagReport) × Solution =>
      matchReport z.1.1 z.1.2 z.2.2.1 :=
    (PTS.fst.pair PTS.snd.snd'.fst').comp pts_matchReport
  exact review_bound M check (fun x => reportBit x.1 x.2) fun x => (matchReport_eq x.1 x.2).symm

theorem solutionBit_time :
    ∃ (time : Poset × Solution → ℕ) (C E : ℕ),
      M.Runs (fun x : Poset × Solution => solutionBit x.1 x.2) time ∧
      ∀ x,
        let w := treewidth (HasseAdj x.1.code.rel)
        time x ≤ C * ((w+2)^(73*(w+1)) * (csize x + 1))^E := by
  refine review_bound M pts_assess.fst' (fun x => solutionBit x.1 x.2) ?_
  intro x
  exact (congrArg Prod.fst (verdict_eq x.1 x.2)).symm

/-- One run suffices to return the validity and optimality bits together. -/
theorem verdict_time :
    ∃ (time : Poset × Solution → ℕ) (C E : ℕ),
      M.Runs (fun x : Poset × Solution => verdict x.1 x.2) time ∧
      ∀ x,
        let w := treewidth (HasseAdj x.1.code.rel)
        time x ≤ C * ((w+2)^(73*(w+1)) * (csize x + 1))^E :=
  review_bound M pts_assess (fun x => verdict x.1 x.2) fun _ => rfl

end HasseJump.Frontier.Transfer.Traversal
