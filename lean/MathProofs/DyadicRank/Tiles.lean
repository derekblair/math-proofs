import MathProofs.DyadicRank.Schedule
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

/-! Account for both partial tile dimensions, including the regime in which
the sibling block is smaller than the inner dimension. -/
noncomputable section
namespace DyadicRank

/-- With one side already of length d, tile the other two lengths a and b. -/
def blocks (a b d : ℝ) : ℕ := ⌈a / d⌉₊ * ⌈b / d⌉₊

def tiled (a b d w : ℝ) : ℝ := blocks a b d * d ^ w

private theorem round_bound (a d : ℝ) (hd : 0 < d) (ha : d ≤ a) :
    (⌈a / d⌉₊ : ℝ) * d ≤ 2 * a := by
  have he : 1 ≤ a / d := (one_le_div hd).mpr ha
  have hh := Nat.ceil_lt_add_one (show 0 ≤ a / d from by linarith)
  have ht : (⌈a / d⌉₊ : ℝ) ≤ 2 * a / d := by
    rw [mul_div_assoc]
    linarith
  exact (le_div_iff₀ hd).mp ht

theorem tiled_le (a b d w : ℝ) (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b) :
    tiled a b d w ≤ 4 * (a * b * d ^ (w - 2)) := by
  have he : d ^ w = d ^ (2 : ℕ) * d ^ (w - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hd]
    norm_num
  have hm := mul_le_mul (round_bound a d hd ha) (round_bound b d hd hb)
    (by positivity) (by have := hd.trans_le ha; positivity)
  unfold tiled blocks
  rw [Nat.cast_mul, he]
  calc
    _ = ((⌈a / d⌉₊ : ℝ) * d) * ((⌈b / d⌉₊ : ℝ) * d) * d ^ (w - 2) := by ring
    _ ≤ 2 * a * (2 * b) * d ^ (w - 2) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

def tileCharge (S R : ℝ) (p : ℕ) (w : ℝ) : ℝ :=
  let s := p / 2
  let t := p - s
  if S < R then tiled S R S w
  else if S < R ^ s then tiled S S R w
  else tiled S (R ^ t) (R ^ s) w

theorem tileCharge_le (S R : ℝ) (p : ℕ) (w : ℝ) (hS : 0 < S) (hR : 1 ≤ R) :
    tileCharge S R p w ≤ 4 * charge S R p w := by
  have hr : 0 < R := by linarith
  unfold tileCharge charge
  dsimp only
  split
  next h => exact tiled_le _ _ _ _ hS le_rfl h.le
  next h =>
    split
    next => exact tiled_le _ _ _ _ hr (le_of_not_gt h) (le_of_not_gt h)
    next h' =>
      exact tiled_le _ _ _ _ (by positivity) (le_of_not_gt h')
        (pow_le_pow_right₀ hR (by omega))

def treeTiles {V : Type} (R : ℝ) (p : ℕ) (w : ℝ) : ℕ → List V → ℝ
  | 0, _ => 0
  | d + 1, vs => if vs.length ≤ 1 then 0 else
    tileCharge vs.length R p w + treeTiles R p w d (left vs) + treeTiles R p w d (right vs)

private theorem treeTiles_local {V : Type} (R : ℝ) (p : ℕ) (w : ℝ)
    (hR : 1 ≤ R) (d : ℕ) (vs : List V) :
    treeTiles R p w d vs ≤ 4 * treeCharge R p w d vs := by
  induction d generalizing vs with
  | zero => simp [treeTiles, treeCharge]
  | succ d ih =>
    rw [treeTiles, treeCharge]
    split
    · simp
    next h =>
      rw [mul_add, mul_add]
      have hs : 0 < (vs.length : ℝ) := by exact_mod_cast (show 0 < vs.length by omega)
      exact add_le_add (add_le_add (tileCharge_le _ _ _ _ hs hR) (ih _)) (ih _)

/-- One multiplication schedule at every split. Costs assume a charge
d^w per square product, independent of the actual multiplication routine. -/
theorem treeTiles_le {V : Type} (R : ℝ) (p : ℕ) (w : ℝ)
    (hR : 1 ≤ R) (hp : 2 ≤ p) (hw : 2 ≤ w) (d : ℕ) (vs : List V) :
    treeTiles R p w d vs ≤ 4 * (d * (vs.length : ℝ) * R ^ exponent p w) :=
  (treeTiles_local _ _ _ hR _ _).trans
    (mul_le_mul_of_nonneg_left (treeCharge_le R p w hR hp hw d vs) (by norm_num))

end DyadicRank
