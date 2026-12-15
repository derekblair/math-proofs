import Mathlib
open BigOperators
namespace SunflowerBalance

-- 5 denotes "no forced first/last"; a mark cannot play both roles.
def Valid (e l : Fin 6) : Prop := e ≠ l ∨ e.val = 5
instance (e l : Fin 6) : Decidable (Valid e l) :=
  inferInstanceAs (Decidable (e ≠ l ∨ e.val = 5))

def signed (e l : Fin 6) (i : Fin 4) : ℤ :=
  if e.val = i.val ∨ l.val = i.val + 1 then 1
  else if e.val = i.val + 1 ∨ l.val = i.val then -1
  else 0

theorem five_score : ∀ e l : Fin 6, Valid e l →
    signed e l 0 + 2 * signed e l 1 + 2 * signed e l 2 + signed e l 3 ≤ 2 := by decide

-- Any finite distribution of valid patterns has a nonpositive weighted
-- contradiction if every adjacent signed mean exceeds 1/3.
theorem five_mixture {Ω : Type*} [Fintype Ω]
    (e l : Ω → Fin 6) (w : Ω → ℝ)
    (hv : ∀ x, Valid (e x) (l x)) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ i : Fin 4, (∑ x, w x) / 3 <
      ∑ x, w x * (signed (e x) (l x) i : ℝ)) : False := by
  have hs : ∀ x : Ω,
      w x * (signed (e x) (l x) 0 : ℝ) +
      2 * (w x * (signed (e x) (l x) 1 : ℝ)) +
      2 * (w x * (signed (e x) (l x) 2 : ℝ)) +
      w x * (signed (e x) (l x) 3 : ℝ) ≤ 2 * w x := by
    intro x
    have hi := five_score (e x) (l x) (hv x)
    have hr : (signed (e x) (l x) 0 : ℝ) + 2 * (signed (e x) (l x) 1 : ℝ) +
         2 * (signed (e x) (l x) 2 : ℝ) + (signed (e x) (l x) 3 : ℝ) ≤ 2 := by exact_mod_cast hi
    calc
      _ = w x * ((signed (e x) (l x) 0 : ℝ) + 2 * (signed (e x) (l x) 1 : ℝ) +
           2 * (signed (e x) (l x) 2 : ℝ) + (signed (e x) (l x) 3 : ℝ)) := by ring
      _ ≤ w x * 2 := mul_le_mul_of_nonneg_left hr (hw x)
      _ = _ := by ring
  have H := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hs x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  linarith [h 0, h 1, h 2, h 3]

-- 3 denotes no forced first (or no forced last).
def early (e : Fin 4) (i : Fin 2) : ℤ :=
  if e.val = i.val then 1 else if e.val = i.val+1 then -1 else 0

theorem three_early_score : ∀ e : Fin 4, early e 0 + 2 * early e 1 ≤ 1 := by decide

def late (l : Fin 4) (i : Fin 2) : ℤ := -(early l i)

theorem three_late_score : ∀ l : Fin 4, 2 * late l 0 + late l 1 ≤ 1 := by decide

theorem three_mixture {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (s : Ω → Fin 2 → ℤ) (a b : ℝ)
    (hw : ∀ x, 0 ≤ w x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=3)
    (hs : ∀ x, a*(s x 0 : ℝ)+b*(s x 1 : ℝ) ≤ 1)
    (h : ∀ i : Fin 2, (∑ x, w x) / 3 < ∑ x, w x * (s x i : ℝ)) : False := by
  have H := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hs x) (hw x))
  have E : (∑ x, w x * (a*(s x 0 : ℝ)+b*(s x 1 : ℝ))) =
      a*(∑ x, w x*(s x 0 : ℝ))+b*(∑ x, w x*(s x 1 : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [E] at H
  simp only [mul_one] at H
  have h0 := h 0
  have h1 := h 1
  rcases lt_or_eq_of_le ha with ha' | ha'
  · have h0' := mul_lt_mul_of_pos_left h0 ha'
    have h1' := mul_le_mul_of_nonneg_left h1.le hb
    have T : a*((∑ x, w x)/3)+b*((∑ x,w x)/3) = ∑ x,w x := by rw [← add_mul, hab]; ring
    linarith
  · have hb' : 0 < b := by linarith
    have h1' := mul_lt_mul_of_pos_left h1 hb'
    have h0' := mul_le_mul_of_nonneg_left h0.le ha
    have T : a*((∑ x, w x)/3)+b*((∑ x,w x)/3) = ∑ x,w x := by rw [← add_mul, hab]; ring
    linarith

theorem two_star_denominator (k s : ℕ) (hs : 1 ≤ s) (ht : s < k) :
    2*k ≤ (s+1)*(k-s+1) := by
  have hk : k = s + (k-s) := by omega
  have hpos : 1 ≤ k-s := by omega
  have hs' : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have ht' : (1 : ℤ) ≤ ((k-s : ℕ) : ℤ) := by exact_mod_cast hpos
  have hk' : (k : ℤ) = (s : ℤ) + ((k-s : ℕ) : ℤ) := by exact_mod_cast hk
  have hp := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ht')
  have R : (2 : ℤ)*(k : ℤ) ≤ ((s : ℤ)+1)*(((k-s : ℕ) : ℤ)+1) := by
    nlinarith
  exact_mod_cast R

#print axioms five_score
#print axioms five_mixture
#print axioms three_early_score
#print axioms three_late_score
#print axioms three_mixture
#print axioms two_star_denominator
end SunflowerBalance
