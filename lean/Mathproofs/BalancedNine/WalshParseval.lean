import Mathlib

/-! Integer Walsh Parseval for the finite Boolean cube. This module checks
the analytical energy identity, not the chart geometry or finite census. -/

namespace Mathproofs.BalancedNine

open scoped BigOperators

abbrev Cube (n : ℕ) := Fin n → Bool

def χ : (n : ℕ) → Cube n → Cube n → ℤ
  | 0, _, _ => 1
  | n + 1, d, x =>
    (if d 0 && x 0 then -1 else 1) * χ n (Fin.tail d) (Fin.tail x)

def walsh (n : ℕ) (f : Cube n → ℤ) (d : Cube n) : ℤ := ∑ x, χ n d x * f x

theorem sum_cube_succ (n : ℕ) (f : Cube (n + 1) → ℤ) :
    ∑ d, f d = ∑ e : Cube n, (f (Fin.cons false e) + f (Fin.cons true e)) := by
  classical
  let E : Bool × Cube n ≃ Cube (n + 1) := Fin.consEquiv (fun _ => Bool)
  have hs : ∑ d, f d = ∑ p : Bool × Cube n, f (E p) :=
    (Equiv.sum_comp E f).symm
  rw [hs, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  change f (Fin.cons true e) + f (Fin.cons false e) = _
  exact add_comm _ _

theorem char_eq_one_or_neg_one (n : ℕ) (d x : Cube n) :
    χ n d x = 1 ∨ χ n d x = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih (Fin.tail d) (Fin.tail x) with h | h <;>
      cases hd : d 0 <;> cases hx : x 0 <;> simp [χ, hd, hx, h]

theorem walsh_cons_false (n : ℕ) (f : Cube (n + 1) → ℤ) (d : Cube n) :
    walsh (n + 1) f (Fin.cons false d) =
      walsh n (fun x => f (Fin.cons false x)) d +
      walsh n (fun x => f (Fin.cons true x)) d := by
  rw [walsh, sum_cube_succ]
  simp [walsh, χ, Finset.sum_add_distrib]

theorem walsh_cons_true (n : ℕ) (f : Cube (n + 1) → ℤ) (d : Cube n) :
    walsh (n + 1) f (Fin.cons true d) =
      walsh n (fun x => f (Fin.cons false x)) d -
      walsh n (fun x => f (Fin.cons true x)) d := by
  rw [walsh, sum_cube_succ]
  simp [walsh, χ, ← sub_eq_add_neg, Finset.sum_sub_distrib]

theorem walsh_parseval (n : ℕ) (f : Cube n → ℤ) :
    (∑ d, walsh n f d ^ 2) = (2 : ℤ)^n * ∑ x, f x ^ 2 := by
  classical
  induction n with
  | zero => simp [walsh, χ]
  | succ n ih =>
    let f₀ : Cube n → ℤ := fun x => f (Fin.cons false x)
    let f₁ : Cube n → ℤ := fun x => f (Fin.cons true x)
    rw [sum_cube_succ n (fun d => walsh (n+1) f d^2)]
    simp only [walsh_cons_false, walsh_cons_true]
    change (∑ d, ((walsh n f₀ d + walsh n f₁ d)^2 +
      (walsh n f₀ d - walsh n f₁ d)^2)) = _
    have expand (a b : ℤ) : (a+b)^2+(a-b)^2 = 2*(a^2+b^2) := by ring
    simp_rw [expand]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ih f₀, ih f₁,
      sum_cube_succ n (fun x => f x^2), Finset.sum_add_distrib]
    simp only [f₀, f₁, pow_succ]
    ring

def indicator {n : ℕ} (B : Finset (Cube n)) (x : Cube n) : ℤ :=
  if x ∈ B then 1 else 0

theorem walsh_indicator_energy (n : ℕ) (B : Finset (Cube n)) :
    (∑ d, walsh n (indicator B) d ^ 2) = (2 : ℤ)^n * (B.card : ℤ) := by
  classical
  rw [walsh_parseval]
  congr 1
  simp [indicator, apply_ite (fun z : ℤ => z^2)]

def negatives {n : ℕ} (B : Finset (Cube n)) (d : Cube n) : Finset (Cube n) :=
  B.filter (fun x => χ n d x = -1)

theorem sum_indicator (n : ℕ) (B : Finset (Cube n)) :
    (∑ x, indicator B x) = (B.card : ℤ) := by
  classical
  simp [indicator]

theorem walsh_indicator_as_cut (n : ℕ) (B : Finset (Cube n)) (d : Cube n) :
    walsh n (indicator B) d = (B.card : ℤ) - 2 * ((negatives B d).card : ℤ) := by
  classical
  have h (x : Cube n) :
      χ n d x * indicator B x = indicator B x - 2 * indicator (negatives B d) x := by
    rcases char_eq_one_or_neg_one n d x with hp | hp <;>
      by_cases hm : x ∈ B <;> simp [hp, indicator, negatives, hm]
  simp [walsh, h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_indicator]

theorem nineteen_point_energy (B : Finset (Cube 7)) (h : B.card = 19) :
    (∑ d, walsh 7 (indicator B) d ^ 2) = 2432 := by
  rw [walsh_indicator_energy, h]
  norm_num

theorem cannot_have_cap (B : Finset (Cube 7)) (h : B.card = 19)
    (cap : Cube 7 → ℤ)
    (each : ∀ d, walsh 7 (indicator B) d ^ 2 ≤ cap d)
    (total : (∑ d, cap d) ≤ 2112) : False := by
  have e := nineteen_point_energy B h
  have b : (∑ d, walsh 7 (indicator B) d ^ 2) ≤ ∑ d, cap d :=
    Finset.sum_le_sum (fun d _ => each d)
  omega

#print axioms walsh_parseval
#print axioms walsh_indicator_energy
#print axioms walsh_indicator_as_cut
#print axioms cannot_have_cap

end Mathproofs.BalancedNine

