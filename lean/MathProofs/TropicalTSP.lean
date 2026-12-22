import MathProofs.TropicalTSP.Exact
import MathProofs.TropicalTSP.Growth

/-! The exact optima are `TSP.cycle` and `TSP.path`. The base and the
quadratic logarithmic correction are given by `TSP.growth`. -/
namespace TSP
open Filter

theorem no_subfour (C b : ℝ) (hb : 0 ≤ b) (hlt : b < 4) :
    ∀ᶠ d : ℕ in atTop, ∀ (V : Type) (P : Family V), Exact P d →
      ∀ f : Tree V, Correct P f → C * b^d < f.leaves := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb (by norm_num))
    ((div_lt_one (by norm_num : (0:ℝ) < 4)).mpr hlt)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_four] with d hd h4
  intro V P e f hf
  change C * (b/4)^d < 1 at hd
  rw [div_pow,← mul_div_assoc,div_lt_one (by positivity)] at hd
  exact hd.trans_le (h4.trans (e.minimal f hf).1)

end TSP
