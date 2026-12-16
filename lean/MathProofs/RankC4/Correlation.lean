import MathProofs.RankC4.Collision

/-! Exact cross-correlation by integer projection tables and backprojection.
The pair expansion is a proof of the algorithm, never a table it builds. -/
noncomputable section
namespace RankC4
open Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {t : ℕ}

def back (h : Label K t → K → ℤ) (u : Label K t) : ℤ :=
  ∑ r : K, hist t (fun z => h z r) u r

lemma back_eq (h : Label K t → K → ℤ) (u : Label K t) :
    back h u = ∑ z, h z (dot z u) := by
  unfold back
  simp only [hist_eq]
  rw [sum_comm]
  simp [dot_comm u]

variable (f g : Label K t → ℤ)

def pairs (z : Label K t) (r : K) : ℤ :=
  ∑ a : K, hist t f z a * hist t g z (a + r)

lemma pairs_eq (z : Label K t) (r : K) :
    pairs f g z r = ∑ v, ∑ w,
      if dot z w = dot z v + r then f v * g w else 0 := by
  simp only [pairs, hist_eq, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp [mul_sum, mul_ite]

theorem back_pairs (u : Label K t) :
    back (pairs f g) u = ∑ v, ∑ w, coincide (v + u) w 0 * (f v * g w) := by
  rw [back_eq]
  simp only [pairs_eq]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp only [coincide, dot_add, add_zero, sum_mul, ite_mul, one_mul, zero_mul]

def scale (K : Type) [Fintype K] (t : ℕ) : ℤ :=
  ((Fintype.card K : ℤ) - 1) * Fintype.card (Label K t)

def numerator (u : Label K t) : ℤ :=
  Fintype.card K * back (pairs f g) u -
    Fintype.card (Label K t) * (∑ v, f v) * (∑ w, g w)

theorem scaled (u : Label K t) :
    numerator f g u = scale K t * ∑ v, f v * g (v + u) := by
  rw [numerator, back_pairs, sub_eq_iff_eq_add]
  simp only [mul_sum, ← mul_assoc, collision, add_mul, sum_add_distrib]
  simp [ite_mul, scale, sum_mul, mul_assoc, add_comm]
  rw [sum_comm]

def corr (u : Label K t) : ℤ := numerator f g u / scale K t

theorem corr_eq (u : Label K t) :
    corr f g u = ∑ v, f v * g (v + u) := by
  have hp : (1 : ℤ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have h : 0 < scale K t := by
    unfold scale
    exact mul_pos (by omega) (by exact_mod_cast Fintype.card_pos)
  rw [corr, scaled, Int.mul_ediv_cancel_left _ h.ne']

end RankC4
