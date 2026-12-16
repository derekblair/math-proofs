import MathProofs.DyadicRank.Bicliques
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Expand the signed recurrence with integer weights. Changing the
combiner from subtraction to addition counts the same recursive leaves
with multiplicity, before any cancellation. -/
noncomputable section
namespace DyadicRank.Sieve
open Finset
variable {V A : Type} {p : ℕ}

abbrev Weight (V : Type) := V → ℤ

def merge (w : Fin (p+1) → Weight V) (i j : Fin p) (x : V) :=
  (if i = j then w 0 x else 1) * w j.succ x

def visit [AddCommMonoid A] (op : A → A → A) :
    (p : ℕ) → (Fin p → Weight V) → (List (Weight V) → A) → A
  | 0, _, f => f []
  | p+1, w, f =>
    op (visit op p (fun i => w i.succ) (fun zs => f (w 0 :: zs)))
      (∑ i : Fin p, visit op p (merge w i) f)

def lift (z : Weight V) := fun x => (z x : ℚ)

theorem lift_merge (w : Fin (p+1) → Weight V) (i : Fin p) :
    (fun j => lift (merge w i j)) = mergeRole (fun j => lift (w j)) i := by
  funext j x
  simp [merge, lift, mergeRole]

def small (M : ℕ) (z : Weight V) := ∀ x, |z x| ≤ (M : ℤ)
def envelope (M p : ℕ) := M^(2^p)

theorem level (M p : ℕ) : envelope (M^2) p = envelope M (p+1) := by
  rw [envelope, envelope, pow_succ' 2 p, pow_mul]

theorem initial (M p : ℕ) (h : 1 ≤ M) : M ≤ envelope M p := by
  simpa [envelope] using pow_le_pow_right₀ h (show 1 ≤ 2^p by exact Nat.one_le_pow p 2 (by decide))

theorem smaller (M : ℕ) (z : Weight V) (h : small M z) : small (M^2) z := by
  intro x
  exact (h x).trans (Int.ofNat_le.mpr (by nlinarith : M ≤ M^2))

theorem merge_small (M : ℕ) (hm : 1 ≤ M) (w : Fin (p+1) → Weight V)
    (h : ∀ i, small M (w i)) (i j : Fin p) : small (M^2) (merge w i j) := by
  intro x
  have h₁ : |if i = j then w 0 x else 1| ≤ (M:ℤ) := by
    split
    · exact h _ x
    · rw [abs_one]; exact_mod_cast hm
  rw [merge, abs_mul, Nat.cast_pow, pow_two]
  exact mul_le_mul h₁ (h _ x) (abs_nonneg _) (by positivity)

/-- Only values at lists actually accessible to the sieve are needed. -/
theorem visit_eq (p M : ℕ) (w : Fin p → Weight V) (hm : 1 ≤ M) (h : ∀ i, small M (w i))
    (f : List (Weight V) → ℤ) (g : List (V → ℚ) → ℚ)
    (he : ∀ zs, zs.length ≤ p → (∀ z ∈ zs, small (envelope M p) z) →
      (f zs : ℚ) = g (zs.map lift)) :
    ((visit (· - ·) p w f : ℤ) : ℚ) = sieve p (fun i => lift (w i)) g := by
  induction p generalizing M f g with
  | zero => exact he [] le_rfl (by simp)
  | succ p ih =>
    have ht : 1 ≤ M^2 := one_le_pow₀ hm
    have hw : ∀ i : Fin p, small (M^2) (w i.succ) := fun i => smaller _ _ (h _)
    rw [visit, sieve, Int.cast_sub, Int.cast_sum]
    apply congrArg₂ (· - ·)
    · apply ih (M^2) _ ht hw
      intro zs hz hh
      rw [level] at hh
      have h₀ : small (envelope M (p+1)) (w 0) := fun x =>
        (h 0 x).trans (Int.ofNat_le.mpr (initial _ _ hm))
      exact he (w 0 :: zs) (by simpa using hz) (by simpa using And.intro h₀ hh)
    · apply sum_congr rfl
      intro i _
      rw [← lift_merge]
      apply ih (M^2) _ ht (merge_small M hm w h i)
      intro zs hz hh
      rw [level] at hh
      exact he zs (by omega) hh

theorem visit_const (p : ℕ) (w : Fin p → Weight V) (c : ℝ) :
    visit (· + ·) p w (fun _ => c) = (p.factorial:ℝ)*c := by
  induction p with
  | zero => simp [visit]
  | succ p ih =>
    simp only [visit, ih, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

theorem visit_le (p : ℕ) (w : Fin p → Weight V) (f : List (Weight V) → ℝ) (c : ℝ)
    (hf : ∀ zs, zs.length ≤ p → f zs ≤ c) :
    visit (· + ·) p w f ≤ (p.factorial:ℝ)*c := by
  induction p generalizing f with
  | zero => simpa [visit] using hf [] (by simp)
  | succ p ih =>
    rw [visit]
    have he := ih (fun i => w i.succ) (fun zs => f (w 0 :: zs))
      (fun zs hz => hf _ (by simpa using hz))
    have hs (i : Fin p) := ih (merge w i) f (fun zs hz => hf zs (by omega))
    refine (add_le_add he (sum_le_sum fun i _ => hs i)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ]
    push_cast
    ring

end DyadicRank.Sieve
