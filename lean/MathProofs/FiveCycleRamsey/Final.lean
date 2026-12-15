import MathProofs.FiveCycleRamsey.Global
import MathProofs.FiveCycleRamsey.RamseyBridge

namespace FiveCycleBound

universe u
variable {V : Type u}

theorem multicolor_five_cycle_upper [Fintype V]
    (k : ℕ) (c : V → V → Fin (k + 1)) (sym : ∀ x y, c x y = c y x)
    (hf : ∀ (i : Fin (k + 1)) (v : V) (p : (colorGraph c sym i).Walk v v),
      p.length = 5 → ¬ p.IsCycle) :
    5 ^ k * (Fintype.card V + 1) ^ 2 ≤ 25 * 54 ^ k * (k + 1).factorial := by
  exact all_colors_closed (by
    intro W fw G dG hh
    exact C5Radius.global_fiveFree W G hh) k c sym (by
    intro i
    exact C5Radius.fiveFree_of_no_walk _ (hf i))

end FiveCycleBound
