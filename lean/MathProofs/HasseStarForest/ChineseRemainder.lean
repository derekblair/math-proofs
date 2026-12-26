import Mathlib

/-!
# The Chinese remainder lift

For moduli `p i` that are pairwise distinct primes and residues `r i`, `crtLift p r` is the
number below the product `∏ i, p i` that is congruent to `r i` modulo `p i`: the value of
Mathlib's `Nat.chineseRemainderOfFinset`.  `crtLift_mod` and `crtLift_lt` record the two
defining properties and `eq_crtLift` the uniqueness that makes the lift a reconstruction: a
number below the product with these residues is the lift (`eq_of_modEq_of_lt_prod`, for
pairwise coprime moduli).  The reduction reconstructs the clique count, which is below
`N ^ k`, from its residues modulo `k` distinct primes above `N`.
-/

namespace HasseStarForest.ChineseRemainder

open scoped BigOperators

variable {k : ℕ}

/-- Distinct primes are pairwise coprime. -/
theorem pairwise_coprime_of_primes (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) :
    (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise (Function.onFun Nat.Coprime p) := by
  rw [Finset.coe_univ]
  exact Set.pairwise_univ.2 fun i j hij =>
    (Nat.coprime_primes (hp i) (hp j)).mpr fun he => hij (hinj he)

/-- Numbers below the product of pairwise coprime moduli that are congruent modulo every
modulus are equal. -/
theorem eq_of_modEq_of_lt_prod {p : Fin k → ℕ}
    (hco : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise (Function.onFun Nat.Coprime p))
    {a b : ℕ} (ha : a < ∏ i, p i) (hb : b < ∏ i, p i) (h : ∀ i, a % p i = b % p i) : a = b := by
  have helper : ∀ x y : ℕ, (∀ i, x % p i = y % p i) →
      (∏ i ∈ Finset.univ, ((p i : ℕ) : ℤ)) ∣ (y : ℤ) - x := fun x y hx =>
    Finset.prod_dvd_of_coprime
      (fun _ hi _ hj hij => (hco hi hj hij).isCoprime)
      (fun i _ => Nat.ModEq.dvd (hx i))
  rw [← Nat.cast_prod] at helper
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.mpr (helper a b h)) ha hb

/-- The Chinese remainder lift of the residues `r i` modulo the distinct primes `p i`: the
number below `∏ i, p i` congruent to `r i` modulo `p i`. -/
noncomputable def crtLift (p r : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ℕ :=
  (Nat.chineseRemainderOfFinset r p Finset.univ (fun i _ => (hp i).ne_zero)
    (pairwise_coprime_of_primes p hp hinj)).val

theorem crtLift_mod (p r : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (i : Fin k) : crtLift p r hp hinj % p i = r i % p i :=
  (Nat.chineseRemainderOfFinset r p Finset.univ (fun i _ => (hp i).ne_zero)
    (pairwise_coprime_of_primes p hp hinj)).prop i (Finset.mem_univ i)

theorem crtLift_lt (p r : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    crtLift p r hp hinj < ∏ i, p i :=
  Nat.chineseRemainderOfFinset_lt_prod r p (fun i _ => (hp i).ne_zero)
    (pairwise_coprime_of_primes p hp hinj)

/-- Uniqueness of the lift: a number below the product with the residues `r i` is the lift. -/
theorem eq_crtLift (p r : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {c : ℕ} (hc : c < ∏ i, p i) (h : ∀ i, c % p i = r i % p i) : c = crtLift p r hp hinj :=
  eq_of_modEq_of_lt_prod (pairwise_coprime_of_primes p hp hinj) hc (crtLift_lt p r hp hinj)
    fun i => (h i).trans (crtLift_mod p r hp hinj i).symm

end HasseStarForest.ChineseRemainder
