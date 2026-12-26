import MathProofs.HasseStarForest.Cut
import MathProofs.HasseStarForest.IntervalPrimeFilter

/-! # The signed prime filter for one concrete item set

For an item set with cut loads, the signed sum over all subsets, each term being the subset's sign
over the product of its cut denominators `(t+1) * p + (load - T)`, reduces modulo a prime `p` above
`T + 1 + ∑ d` to the signed number of subsets carrying exactly `T` across every cut, times the
inverse of `K!`.  This is §3 of the written reduction with the abstract filter
`IntervalPrimeFilter.normalizedWeightedRange` applied to the actual cut-load sum. -/

namespace HasseStarForest.SignedFilter

open scoped BigOperators
open IntervalPrimeFilter HasseStarForest.Cut

variable {K p : ℕ} {E : Type*} [Fintype E]

/-- The load error at the cut behind anchor `t`: load minus the prescribed supply. -/
def cutError (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (S : Finset E) (T : ℤ)
    (t : ℕ) : ℤ := cutLoad src dst d S (t + 1) - T

/-- Signed, prime-normalized volume: each subset contributes its sign over the product of the
rational reciprocals of its `K` cut denominators `(t+1) * p + (load - T)`. -/
def signedSum (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ) : ℚ :=
  ∑ S ∈ Finset.powerset (Finset.univ : Finset E),
    (Int.cast ((-1 : ℤ) ^ (S.card : ℕ)) : ℚ) * ∏ t ∈ Finset.range K,
      (1 : ℚ) / (denominator p (t + 1) (cutError src dst d S T t) : ℤ)

open Classical in
/-- Signed number of subsets whose load is `T` on every cut. -/
noncomputable def signedCount (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) : ℤ :=
  ∑ S ∈ Finset.powerset (Finset.univ : Finset E),
    if ∀ t ∈ Finset.range K, cutError src dst d S T t = 0 then (-1 : ℤ) ^ (S.card : ℕ) else 0

variable (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ)

theorem sum_subset_le (S : Finset E) (f : E → ℕ) :
    (∑ e ∈ S, ((f e) : ℤ)) ≤ ∑ e ∈ Finset.univ, ((f e) : ℤ) := by
  classical
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  have h : 0 ≤ ∑ e ∈ Finset.univ \ S, ((f e) : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
  omega

theorem cutError_bounds (S : Finset E) (t : ℕ) :
    -T ≤ cutError src dst d S T t ∧
      cutError src dst d S T t ≤ ∑ e ∈ Finset.univ, ((d e) : ℤ) - T := by
  have h1 := cutLoad_nonneg src dst d S (t + 1)
  have h2 := (cutLoad_le src dst d S (t + 1)).trans (sum_subset_le S d)
  simp only [cutError]
  constructor <;> omega

/-- The signed exact-load count as a residue. -/
theorem signedCount_cast [Fact p.Prime] :
    (signedCount src dst d T : ZMod p) =
      ∑ S ∈ Finset.powerset (Finset.univ : Finset E),
        (if ∀ t ∈ Finset.range K, cutError src dst d S T t = 0 then
          (Int.cast ((-1 : ℤ) ^ (S.card : ℕ)) : ZMod p) else 0) := by
  unfold signedCount
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp

/-- `K! * p ^ K` times the signed sum reduces to the signed exact-load count itself: the terms
missing a load condition vanish modulo `p`, and a term meeting every condition contributes
exactly its sign because `∏ t = K!`. -/
theorem signedSum_reduces [Fact p.Prime] (hpT : 0 ≤ T) (hKp : K < p)
    (hp : T + 1 + ∑ e ∈ Finset.univ, ((d e) : ℤ) < (p : ℤ)) :
    Reduces p ((K.factorial : ℚ) * (p : ℚ) ^ K * signedSum src dst d T p)
      (signedCount src dst d T) := by
  have hδ : ∀ S ∈ Finset.powerset (Finset.univ : Finset E), ∀ i ∈ Finset.range K,
      (cutError src dst d S T i).natAbs < p := by
    intro S _ i _
    have hb := cutError_bounds src dst d T S i
    by_cases hz : 0 ≤ cutError src dst d S T i
    · have he := Int.natAbs_of_nonneg hz
      refine (Nat.cast_lt (α := ℤ)).mp ?_
      rw [he]
      linarith
    · have hn : 0 ≤ -(cutError src dst d S T i) := by omega
      have he := Int.natAbs_of_nonneg hn
      rw [Int.natAbs_neg] at he
      refine (Nat.cast_lt (α := ℤ)).mp ?_
      rw [he]
      linarith
  have h0 := normalizedWeightedRange (p := p) (Finset.powerset (Finset.univ : Finset E)) K
    (fun S => (-1 : ℤ) ^ (S.card : ℕ)) (fun S i => cutError src dst d S T i) hKp hδ
  have hpow (S : Finset E) : ∏ i ∈ Finset.range K,
        (p : ℚ) / (denominator p (i + 1) (cutError src dst d S T i) : ℤ) =
      (p : ℚ) ^ K * ∏ i ∈ Finset.range K,
        (1 : ℚ) / (denominator p (i + 1) (cutError src dst d S T i) : ℤ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, div_eq_mul_inv,
      ← Finset.prod_inv_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (one_div _).symm
  have hL : (∑ S ∈ Finset.powerset (Finset.univ : Finset E),
        (Int.cast ((-1 : ℤ) ^ (S.card : ℕ)) : ℚ) * ∏ i ∈ Finset.range K,
          (p : ℚ) / (denominator p (i + 1) (cutError src dst d S T i) : ℤ)) =
      (p : ℚ) ^ K * signedSum src dst d T p := by
    unfold signedSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    show (Int.cast ((-1 : ℤ) ^ (S.card : ℕ)) : ℚ) * ∏ i ∈ Finset.range K,
          (p : ℚ) / (denominator p (i + 1) (cutError src dst d S T i) : ℤ) =
        (p : ℚ) ^ K *
          ((Int.cast ((-1 : ℤ) ^ (S.card : ℕ)) : ℚ) * ∏ t ∈ Finset.range K,
            (1 : ℚ) / (denominator p (t + 1) (cutError src dst d S T t) : ℤ))
    rw [hpow S]
    ring
  have hR : (∑ S ∈ Finset.powerset (Finset.univ : Finset E),
        if ∀ i ∈ Finset.range K, cutError src dst d S T i = 0 then
          (Int.cast ((-1 : ℤ) ^ (S.card : ℕ)) : ZMod p) * (K.factorial : ZMod p) ⁻¹ else 0) =
      (signedCount src dst d T : ZMod p) * (K.factorial : ZMod p) ⁻¹ := by
    rw [signedCount_cast, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    split_ifs <;> ring
  rw [hL, hR] at h0
  have hK : (K.factorial : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hd => (not_le_of_gt hKp) (((Fact.out : p.Prime).dvd_factorial).mp hd)
  have h1 := reducesMul (reducesInt (p := p) (K.factorial : ℤ)) h0
  simp only [Int.cast_natCast] at h1
  convert h1 using 1
  · ring
  · symm
    rw [← mul_assoc, mul_right_comm, mul_inv_cancel₀ hK, one_mul]

end HasseStarForest.SignedFilter
