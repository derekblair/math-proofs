import MathProofs.DyadicRank.Layout
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Arithmetic of the proposed square-block schedule. Charges are explicit
real expressions, independent of the implementation of matrix multiplication. -/
noncomputable section
namespace DyadicRank

def exponent (p : ℕ) (w : ℝ) := (p : ℝ) - (p / 2 : ℕ) * (3 - w)

theorem theta_exponent (w : ℝ) : exponent 3 w = w := by
  norm_num [exponent]

def charge (S R : ℝ) (p : ℕ) (w : ℝ) : ℝ :=
  let s := p / 2
  let t := p - s
  if S < R then S * R * S ^ (w - 2)
  else if S < R ^ s then S * S * R ^ (w - 2)
  else S * R ^ t * (R ^ s) ^ (w - 2)

theorem charge_le (S R : ℝ) (p : ℕ) (w : ℝ) (hS : 0 ≤ S) (hR : 1 ≤ R)
    (hp : 2 ≤ p) (hw : 2 ≤ w) : charge S R p w ≤ S * R ^ exponent p w := by
  let s := p / 2
  let t := p - s
  have hs : 1 ≤ s := by unfold s; omega
  have ht : s ≤ t := by unfold t s; omega
  have hr : 0 < R := by linarith
  have hr' : R ≤ R ^ s := by simpa using pow_le_pow_right₀ hR hs
  have hm : R ^ s ≤ R ^ t := pow_le_pow_right₀ hR ht
  have he : exponent p w = (t : ℝ) + (s : ℝ) * (w - 2) := by
    have h : (p : ℝ) = (t : ℝ) + s := by
      exact_mod_cast (show p = t + s from by unfold t s; omega)
    change (p : ℝ) - (s : ℝ) * (3 - w) = _
    linarith
  rw [he, Real.rpow_add hr, Real.rpow_natCast, Real.rpow_natCast_mul hr.le, ← mul_assoc]
  unfold charge
  dsimp only
  split
  · rename_i h
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hr'.trans hm) hS)
      (Real.rpow_le_rpow hS (h.le.trans hr') (sub_nonneg.mpr hw))
      (Real.rpow_nonneg hS _) (by positivity)
  · split
    · rename_i h
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h.le.trans hm) hS)
        (Real.rpow_le_rpow hr.le hr' (sub_nonneg.mpr hw))
        (Real.rpow_nonneg hr.le _) (by positivity)
    · exact le_rfl

/-- One charge per internal node. Constant orientation and path-count
multipliers are omitted. -/
def treeCharge {V : Type} (R : ℝ) (p : ℕ) (w : ℝ) : ℕ → List V → ℝ
  | 0, _ => 0
  | d + 1, vs => if vs.length ≤ 1 then 0 else
    charge vs.length R p w + treeCharge R p w d (left vs) + treeCharge R p w d (right vs)

theorem treeCharge_le {V : Type} (R : ℝ) (p : ℕ) (w : ℝ)
    (hR : 1 ≤ R) (hp : 2 ≤ p) (hw : 2 ≤ w) (d : ℕ) (vs : List V) :
    treeCharge R p w d vs ≤ d * (vs.length : ℝ) * R ^ exponent p w := by
  have hr : 0 < R := by linarith
  induction d generalizing vs with
  | zero => simp [treeCharge]
  | succ d ih =>
    rw [treeCharge]
    split
    · positivity
    · have he : ((left vs).length : ℝ) + (right vs).length = vs.length := by
        exact_mod_cast (show (left vs).length + (right vs).length = vs.length by
          rw [← List.length_append, join])
      refine (add_le_add (add_le_add (charge_le _ _ _ _ (by positivity) hR hp hw)
        (ih (left vs))) (ih (right vs))).trans_eq ?_
      rw [Nat.cast_succ]
      linear_combination (d : ℝ) * R ^ exponent p w * he

end DyadicRank
