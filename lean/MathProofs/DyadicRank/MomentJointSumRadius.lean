import MathProofs.DyadicRank.MomentJointPin
import MathProofs.DyadicRank.ProfileOutput

/-! A direct count of all possible tuples bounds the signed
pin before or after splitting. This estimate also covers zero
weights and does not require an order or a looplessness test. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Cache.Slots.Deferred.Direct (outputBits)
open Finset
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ} {w : Rows n p}

theorem product_le (hw : ∀ j, small M (w j)) (x y : Fin n) (g : Fin p → Fin n) :
    |monomial w x y g| ≤ (M:ℤ)*M*(M:ℤ)^p := by
  rw [monomial,abs_mul,abs_mul]
  refine mul_le_mul (mul_le_mul (hw (.inl false) x) (hw (.inl true) y)
    (abs_nonneg _) (by positivity)) ?_ (abs_nonneg _) (by positivity)
  rw [Finset.abs_prod]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := (univ : Finset (Fin p))) (fun i _ => abs_nonneg (w (.inr i) (g i)))
      (fun i _ => hw (.inr i) (g i))

theorem entry_lt (N : Input n) (hw : ∀ j, small M (w j)) (i : Role p) (a : Fin n) :
    |entry N w i a| < ((2^outputBits n M p : ℕ) : ℤ) := by
  classical
  have hb : WordSieve.bound n M p < 2^outputBits n M p :=
    Nat.le_pow_clog (by decide : 1 < 2) (WordSieve.bound n M p+1)
  refine lt_of_le_of_lt ?_ (Int.ofNat_lt.mpr hb)
  unfold entry
  calc
    _ ≤ ∑ _x : Fin n, ∑ _y : Fin n, ∑ _g : Fin p → Fin n, (M:ℤ)*M*(M:ℤ)^p := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)))
      have hz : |(0 : ℤ)| ≤ (M:ℤ)*M*(M:ℤ)^p := by rw [abs_zero]; positivity
      unfold summand
      split_ifs <;> first | exact product_le hw x y g | exact hz
    _ = _ := by
      simp only [WordSieve.bound,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
        Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,pow_add,mul_pow]
      ring

end DyadicRank.MomentJoint
