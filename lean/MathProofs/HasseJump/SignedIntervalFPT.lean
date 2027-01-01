import MathProofs.HasseJump.SignedIntervalTime
import MathProofs.HasseJump.SignedIntervalWidth

/-! # Signed batches at the smaller of the two widths

The same machine handles every instance, even within a family where
different inputs use different reasons for a small width.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Targets (Source)

noncomputable def byWidth : Parameterized where
  I := Request
  size := Biclique.measure
  param := fun u => width u.1

theorem deliver_time (M : CostModel) :
    ∃ (t : Request → ℕ) (C e : ℕ), M.Runs deliver t ∧ ∀ u,
      t u + csize (deliver u) ≤ C * ((allowance (width u.1)+1) *
        (Biclique.measure u+1))^e := by
  obtain ⟨⟨t,run,a⟩,b⟩ := deliver_cost M
  obtain ⟨C,e,le⟩ := a.add b
  refine ⟨t,C,e,run,fun u => (le u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  rw [cost,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem deliver_fpt (M : CostModel) :
    ∃ t, M.Runs deliver t ∧ FPTBound byWidth (fun u => t u + csize (deliver u)) := by
  obtain ⟨t,C,e,run,bound⟩ := deliver_time M
  refine ⟨t,run,fun a => C*(allowance a+1)^e,e,fun u => ?_⟩
  simpa only [byWidth,mul_pow,Nat.mul_assoc] using bound u

theorem palette_bound (x : Source) (b : ℕ)
    (h : Biclique.Thin (HasseAdj x.1.code.rel) b ∨ cluster x ≤ b) :
    width x ≤ max (3 * (Search.coverWidth x.1 * max 1 b)) b := by
  rcases h with thin | small
  · have le := ((Biclique.sandwich x.1).2.trans (Nat.sub_le _ _)).trans
      (Nat.mul_le_mul_left 3 (Biclique.parameter_le x.1 thin))
    exact (min_le_left _ _).trans (le.trans (le_max_left _ _))
  exact (width_le x).trans (small.trans (le_max_right _ _))

theorem palette_time (M : CostModel) :
    ∃ (t : Request → ℕ) (e : ℕ), M.Runs deliver t ∧
      ∀ h : ℕ → ℕ, ∃ f : ℕ → ℕ, ∀ u : Request,
        (Biclique.Thin (HasseAdj u.1.1.code.rel) (h (Search.coverWidth u.1.1)) ∨
          cluster u.1 ≤ h (Search.coverWidth u.1.1)) →
        t u + csize (deliver u) ≤ f (Search.coverWidth u.1.1) * (Biclique.measure u + 1)^e := by
  obtain ⟨t,run,g,e,bound⟩ := deliver_fpt M
  refine ⟨t,e,run,fun h => ⟨fun k => Param.sup g (max (3 * (k * max 1 (h k))) (h k)),
    fun u small => ?_⟩⟩
  exact (bound u).trans (Nat.mul_le_mul_right _ (Param.le_sup g (palette_bound u.1 _ small)))

end HasseJump.Clique.Active.Interval
