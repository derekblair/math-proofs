import MathProofs.HasseJump.ExpressionSpace
import MathProofs.HasseJump.OrientQueryTime

/-! # Query costs at the least palette after expression search

The machine receives the prepared data. The time statements specialize
its bound to the output of synthesis. They do not charge synthesis.
-/

namespace HasseJump.Clique.Search
open HasseTreedepth Param Slots.Syntax

variable {M : CostModel} {A B : Type} [Code A] [Code B]

def queryBudget (P : Poset) (extra : ℕ) :=
  space P.code.N (coverWidth P) + Compiler.allowance (4*coverWidth P + extra)

theorem prepared_time {f : Orientation.Data → B} {extra : ℕ}
    (h : Within M (fun q : Orientation.Data =>
      csize q + Compiler.allowance (4*q.2.1+extra)) f) :
    ∃ (τ : Orientation.Data → ℕ) (C e : ℕ), M.Runs f τ ∧
      ∀ P, τ (prepare P) ≤ C * (queryBudget P extra + 1)^e := by
  obtain ⟨τ,run,C,e,le⟩ := h.1
  refine ⟨τ,C,e,run,fun P => (le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  exact Nat.succ_le_succ (Nat.add_le_add_right (prepared_size P) _)

def After (M : CostModel) (f : Orientation.Data × A → B) : Prop :=
  ∃ (τ : Orientation.Data × A → ℕ) (C e : ℕ), M.Runs f τ ∧
    ∀ P a, τ (prepare P,a) ≤ C * (queryBudget P 2 + csize a + 2)^e

theorem after_prepare {f : Orientation.Data × A → B}
    (h : Within M (fun q : Orientation.Data × A =>
      csize q + Compiler.allowance (4*q.1.2.1+2)) f) : After M f := by
  obtain ⟨τ,run,C,e,le⟩ := h.1
  refine ⟨τ,C,e,run,fun P a => (le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  change csize (prepare P,a) + Compiler.allowance (4*coverWidth P+2) + 1 ≤
    queryBudget P 2 + csize a + 2
  rw [csize_prod,queryBudget]
  have := prepared_size P
  omega

theorem report_time (M : CostModel) :
    ∃ (τ : Orientation.Data → ℕ) (C e : ℕ), M.Runs Orientation.report τ ∧
      ∀ P, τ (prepare P) ≤ C * (queryBudget P 0 + 1)^e :=
  prepared_time (extra := 0) Orientation.report_time

theorem first_time (M : CostModel) :
    ∃ (τ : Orientation.Data → ℕ) (C e : ℕ), M.Runs Orientation.firstList τ ∧
      ∀ P, τ (prepare P) ≤ C * (queryBudget P 2 + 1)^e :=
  prepared_time (extra := 2) Orientation.first_time

theorem indexing_time (M : CostModel) :
    After M Orientation.conditioned ∧ After M Orientation.indexWalk ∧
      After M Orientation.vertices :=
  ⟨after_prepare Orientation.conditioned_time,after_prepare Orientation.index_time,
    after_prepare Orientation.vertices_time⟩

end HasseJump.Clique.Search
