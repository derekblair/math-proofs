import Mathlib

namespace BalancedNine.MeanEnergy
open scoped BigOperators

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

def energy (ω : Y → X → ℤ) (f : X → ℤ) : ℤ :=
  ∑ y, (∑ x, f x * ω y x)^2

theorem orthogonal_energy (ω : Y → X → ℤ) (n : ℤ)
    (orth : ∀ i j, (∑ y, ω y i * ω y j) = if i = j then n else 0)
    (f : X → ℤ) : energy ω f = n * ∑ x, f x ^ 2 := by
  classical
  unfold energy
  calc
    _ = ∑ y, ∑ i, ∑ j, (f i * f j) * (ω y i * ω y j) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, ∑ y, (f i * f j) * (ω y i * ω y j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i, n * f i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ j, (if j = i then n * f i ^ 2 else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.mul_sum, orth]
          by_cases h : i = j
          · subst j
            simp [pow_two, mul_comm]
          · simp [h, Ne.symm h]
        _ = _ := by simp
    _ = _ := (Finset.mul_sum ..).symm

/-- Turning on a magnitude-two coefficient adds four to the coefficient square.
Changing a sign alone leaves the square unchanged. -/
theorem update_of_square_difference (ω : Y → X → ℤ) (n : ℤ)
    (orth : ∀ i j, (∑ y, ω y i * ω y j) = if i = j then n else 0)
    (f g : X → ℤ) (added : Finset X)
    (h : ∀ x, g x ^ 2 = f x ^ 2 + if x ∈ added then 4 else 0) :
    energy ω g = energy ω f + 4 * n * added.card := by
  rw [orthogonal_energy ω n orth g, orthogonal_energy ω n orth f]
  have hsum : (∑ x, g x ^ 2) = (∑ x, f x ^ 2) + 4 * added.card := by
    calc
      _ = ∑ x, (f x ^ 2 + if x ∈ added then 4 else 0) :=
        Finset.sum_congr rfl fun x _ => h x
      _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_filter]
        simp [mul_comm]
  rw [hsum]
  ring

theorem update64 (ω : Y → X → ℤ)
    (orth : ∀ i j, (∑ y, ω y i * ω y j) = if i = j then 64 else 0)
    (f g : X → ℤ) (added : Finset X)
    (h : ∀ x, g x ^ 2 = f x ^ 2 + if x ∈ added then 4 else 0) :
    energy ω g = energy ω f + 256 * added.card := by
  have hh := update_of_square_difference ω 64 orth f g added h
  norm_num at hh
  exact hh

#print axioms orthogonal_energy
#print axioms update_of_square_difference
#print axioms update64

end BalancedNine.MeanEnergy


namespace BalancedNine.MeanEnergy

private def cubeBit (a b : Bool) : ℤ :=
  if a && b then -1 else 1

def cubeSign {m : ℕ} (y x : Fin m → Bool) : ℤ :=
  ∏ i, cubeBit (y i) (x i)

private def flipCoordinate {m : ℕ} (i : Fin m) : Equiv.Perm (Fin m → Bool) where
  toFun y j := if j = i then !y j else y j
  invFun y j := if j = i then !y j else y j
  left_inv y := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv y := by
    funext j
    by_cases h : j = i <;> simp [h]

theorem cubeSign_orthogonal (m : ℕ) (a b : Fin m → Bool) :
    (∑ y : Fin m → Bool, cubeSign y a * cubeSign y b) =
      if a = b then (2 : ℤ)^m else 0 := by
  classical
  by_cases h : a = b
  · subst b
    have hprod (y : Fin m → Bool) : cubeSign y a * cubeSign y a = 1 := by
      rw [cubeSign, ← Finset.prod_mul_distrib]
      calc
        _ = ∏ _i : Fin m, (1 : ℤ) := by
          apply Finset.prod_congr rfl
          intro i _
          cases hy : y i <;> cases ha : a i <;> decide
        _ = _ := by simp
    simp [hprod]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra hs
      push Not at hs
      exact h (funext hs)
    let productTerm (y : Fin m → Bool) (j : Fin m) :=
      cubeBit (y j) (a j) * cubeBit (y j) (b j)
    let g (y : Fin m → Bool) := cubeSign y a * cubeSign y b
    have hprod (y : Fin m → Bool) :
        g y = productTerm y i * ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, productTerm y j := by
      change cubeSign y a * cubeSign y b = _
      rw [cubeSign, cubeSign, ← Finset.prod_mul_distrib]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hflip (y : Fin m → Bool) : g (flipCoordinate i y) = -g y := by
      rw [hprod, hprod]
      have hrest :
          (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, productTerm (flipCoordinate i y) j) =
            ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, productTerm y j := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [productTerm, flipCoordinate, (Finset.mem_erase.mp hj).1]
      rw [hrest]
      have hfirst : productTerm (flipCoordinate i y) i = -productTerm y i := by
        cases hy : y i <;> cases ha : a i <;> cases hb : b i <;>
          simp_all [productTerm, flipCoordinate, cubeBit]
      rw [hfirst, neg_mul]
    have hn : (∑ y, -g y) = ∑ y, g y := by
      calc
        _ = ∑ y, g (flipCoordinate i y) := Finset.sum_congr rfl fun y _ => (hflip y).symm
        _ = _ := Equiv.sum_comp (flipCoordinate i) g
    rw [Finset.sum_neg_distrib] at hn
    have hz : (∑ y, g y) = 0 := by omega
    simpa [g, h] using hz

theorem cubeEnergy6 (f g : (Fin 6 → Bool) → ℤ)
    (added : Finset (Fin 6 → Bool))
    (h : ∀ x, g x ^ 2 = f x ^ 2 + if x ∈ added then 4 else 0) :
    energy cubeSign g = energy cubeSign f + 256 * added.card := by
  apply update64 _ _ f g added h
  intro a b
  simpa using cubeSign_orthogonal 6 a b

#print axioms cubeSign_orthogonal
#print axioms cubeEnergy6

end BalancedNine.MeanEnergy


namespace BalancedNine.MeanEnergy

open scoped BigOperators

/-- Multiplying each row by a possibly different sign does not change energy. -/
theorem signedRowEnergy {X Y : Type*} [Fintype X] [Fintype Y]
    (ω : Y → X → ℤ) (f : X → ℤ) (sign : Y → ℤ)
    (hs : ∀ y, (sign y)^2 = 1) :
    energy (fun y x => sign y * ω y x) f = energy ω f := by
  unfold energy
  apply Finset.sum_congr rfl
  intro y _
  have h : (∑ x, f x * (sign y * ω y x)) = sign y * ∑ x, f x * ω y x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h, mul_pow, hs y, one_mul]

#print axioms signedRowEnergy

end BalancedNine.MeanEnergy

