import MathProofs.HasseStarForest.ItemPolynomial

/-! Regroup the promised interval-star integrand before taking its ordered moment.
One index per endpoint pair suffices, even for repeated sizes and arbitrary padding. -/

namespace HasseStarForest.IntervalGrouping

open Finset ItemPolynomial MvPolynomial OrderedIntegral
noncomputable section

variable {E : Type} {K : ℕ}

/-- Signed coefficient at degree h of the product of the factors (1 - z^d). -/
def signedCoeff (s : Finset E) (d : E → ℕ) (h : ℕ) : ℚ :=
  ∑ u ∈ s.powerset.filter (fun u => ∑ e ∈ u, d e = h), (-1 : ℚ) ^ u.card

theorem block [DecidableEq E] (s : Finset E) (d : E → ℕ) (x y : MvPolynomial (Fin K) ℚ) :
    ∏ e ∈ s, (y ^ d e - x ^ d e) =
      ∑ h ∈ range ((∑ e ∈ s, d e) + 1),
        C (signedCoeff s d h) * x ^ h * y ^ ((∑ e ∈ s, d e) - h) := by
  rw [prod_sub_expand s (fun e => y ^ d e) (fun e => x ^ d e)]
  have hm : ∀ u ∈ s.powerset, (∑ e ∈ u, d e) ∈ range ((∑ e ∈ s, d e) + 1) := by
    intro u hu
    exact mem_range.mpr (Nat.lt_succ_of_le (sum_le_sum_of_subset (mem_powerset.mp hu)))
  rw [← sum_fiberwise_of_maps_to (g := fun u => ∑ e ∈ u, d e) hm]
  apply sum_congr rfl
  intro h _
  rw [signedCoeff, map_sum, sum_mul, sum_mul]
  apply sum_congr rfl
  intro u hu
  obtain ⟨hs, he⟩ := mem_filter.mp hu
  have hd := sum_sdiff (mem_powerset.mp hs) (f := d)
  have ht : (∑ e ∈ s \ u, d e) = (∑ e ∈ s, d e) - h := by omega
  rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, he, ht, map_pow, map_neg, map_one]

abbrev Slot (k : ℕ) := Fin k × Option (Fin k)

variable [Fintype E] (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ)

def items (i : Slot K) := univ.filter fun e => (src e, dst e) = i

def mass (i : Slot K) := ∑ e ∈ items src dst i, d e

def endpoint (i : Slot K) : MvPolynomial (Fin K) ℚ :=
  match i.2 with
  | none => 1
  | some j => X j


theorem blocks :
    ∏ e, itemPoly ℚ src dst d e =
      ∏ i : Slot K, ∏ e ∈ items src dst i, (endpoint i ^ d e - X i.1 ^ d e) := by
  rw [← Finset.prod_fiberwise univ (fun e => (src e, dst e)) (itemPoly ℚ src dst d)]
  refine prod_congr rfl fun i _ => prod_congr rfl fun e he => ?_
  have h : (src e, dst e) = i := (mem_filter.mp he).2
  subst i
  cases hd : dst e <;> simp [itemPoly, capPoly, endpoint, hd]

theorem grouped (D : Fin K → ℕ) :
    oraclePoly ℚ src dst d D =
      ∑ h ∈ Fintype.piFinset (fun i => range (mass src dst d i + 1)),
        padPoly ℚ D * ∏ i : Slot K,
          C (signedCoeff (items src dst i) d (h i)) * X i.1 ^ h i *
            endpoint i ^ (mass src dst d i - h i) := by
  classical
  rw [oraclePoly, blocks]
  simp_rw [block]
  rw [prod_univ_sum, mul_sum]
  rfl

def contribution (i : Slot K) (a b : ℕ) (t : Fin K) :=
  (if i.1 = t then a else 0) + (if i.2 = some t then b else 0)

theorem endpoints (i : Slot K) (a b : ℕ) :
    X i.1 ^ a * endpoint i ^ b =
      ∏ t, X t ^ contribution i a b t := by
  have single (j : Fin K) (n : ℕ) :
      (∏ t : Fin K, (X t : MvPolynomial (Fin K) ℚ) ^ (if j = t then n else 0)) =
        X j ^ n := by
    rw [prod_eq_single j]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  simp only [contribution, pow_add, prod_mul_distrib, single]
  cases h : i.2 <;> simp [endpoint, h]

theorem groupedMoment (D : Fin K → ℕ) :
    orderedMoment (oraclePoly ℚ src dst d D) =
      ∑ h ∈ Fintype.piFinset (fun i => range (mass src dst d i + 1)),
        (∏ i, signedCoeff (items src dst i) d (h i)) *
          monoDen (fun t => D t + ∑ i, contribution i (h i) (mass src dst d i - h i) t) := by
  rw [grouped, orderedMoment_sum]
  apply sum_congr rfl
  intro h _
  simp_rw [mul_assoc, endpoints]
  rw [prod_mul_distrib, ← map_prod, mul_left_comm, orderedMoment_const_mul]
  congr 1
  rw [← orderedMoment_mono, padPoly, prod_comm (s := univ) (t := univ)]
  simp_rw [prod_pow_eq_pow_sum, pow_add, prod_mul_distrib]

end
end HasseStarForest.IntervalGrouping
