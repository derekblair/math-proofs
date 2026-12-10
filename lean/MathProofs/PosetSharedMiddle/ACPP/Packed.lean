import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

/-!
# Packed sequences (ACPP v2, Appendix A; [BFT95, §2]; [KS84, §3])

ACPP v2 proves Lemma 2.3 in its Appendix A with the packed sequences of Kahn and Saks
[KS84, §3], as presented in [BFT95, §2]. This file transcribes the definitions and proves the
height formulas.

* `IsPacked q u a b`: the pair `(a, b)` is packed with parameters `(q, u)` (ACPP v2,
  Appendix A, which follows [BFT95, §2]).
* `seqHeight a b = ∑_{i ≥ 1} i (a_i - b_i)`, the height of a pair of sequences.
* `IsPacked.exists_level`: the height formulas [BFT95, (2.9)–(2.10)] (ACPP (A.2)) and the
  ranges [BFT95, (2.7)–(2.8)] of the two cases.

## Levels

Write `λ_{2m}(u) = (1+u)^m (1+2u)` and `λ_{2m+1}(u) = (1+u)^m (1+2u+2u²)` (`packLam`).
By [BFT95, (2.7)–(2.8)], a packed pair with parameters `(q, u)` is in case (ii) with
`k = m + 1` exactly when `λ_{2m}(u) ≤ 1/q ≤ λ_{2m+1}(u)`, and in case (i) with `k = m + 2`
exactly when `λ_{2m+1}(u) ≤ 1/q ≤ λ_{2m+2}(u)`. We say that `(q, u)` lies on level `l` when
`λ_l(u) ≤ 1/q ≤ λ_{l+1}(u)` (`PackLevel`), and write `packPhi l q u` for the height formula
of that case. Decreasing `u` from `1` moves `(q, u)` up through the levels `0, 1, 2, …`,
which is [BFT95, §2]: "decreasing `θ` from 1 to 0 leads us through the cases in order:
Case (ii), `k = 1`; Case (i), `k = 2`; Case (ii), `k = 2`; Case (i), `k = 3`; etc."
-/

namespace PosetSharedMiddle

/-! ### Definitions -/

/-- ACPP v2, Appendix A (after [BFT95, §2] and [KS84, §3]): "A pair of nonnegative sequences
`(a_i)_{i≥1}` and `(b_i)_{i≥1}` is called *packed* with parameters `(q, u)` if, for some
integer `k ≥ 1`, `b_i = qu(1-u)^{i-1}` (`i ≥ 1`), `a_i = qu(1+u)^{i-1}` (`1 ≤ i ≤ k`), and
`a_{k+1} + a_{k+2} = 1 - q - ∑_{i=1}^k a_i`, `a_i = 0` (`i > k + 2`), with one of the
following two conditions: (i) `k ≥ 2`, `a_{k+2} = 0`, and `u/(1+u) ≤ a_{k+1}/a_k ≤ 1`.
(ii) `a_{k+1} = a_k + a_{k+2}` and `1 ≤ a_{k+1}/a_k ≤ 1 + u`."

ACPP fixes `q ∈ (0, 67/242]` and `u ∈ (0, 1]`; here `0 < q` and `u ∈ (0, 1]` are part of
the definition, and the upper bound on `q` is imposed where packed pairs are used. The
sequences are indexed from `1`; their values at `0` play no role. -/
def IsPacked (q u : ℝ) (a b : ℕ → ℝ) : Prop :=
  0 < q ∧ 0 < u ∧ u ≤ 1 ∧ (∀ i, 1 ≤ i → 0 ≤ a i ∧ 0 ≤ b i) ∧
    ∃ k : ℕ, 1 ≤ k ∧ (∀ i, 1 ≤ i → b i = q * u * (1 - u) ^ (i - 1)) ∧
      (∀ i, 1 ≤ i → i ≤ k → a i = q * u * (1 + u) ^ (i - 1)) ∧
      a (k + 1) + a (k + 2) = 1 - q - ∑ i ∈ Finset.Icc 1 k, a i ∧
      (∀ i, k + 2 < i → a i = 0) ∧
      ((2 ≤ k ∧ a (k + 2) = 0 ∧ u / (1 + u) ≤ a (k + 1) / a k ∧ a (k + 1) / a k ≤ 1) ∨
        (a (k + 1) = a k + a (k + 2) ∧ 1 ≤ a (k + 1) / a k ∧ a (k + 1) / a k ≤ 1 + u))

/-- ACPP v2, Appendix A: the height `∑_{i≥1} i (a_i - b_i)` of a pair of sequences. The
term `i = 0` vanishes. -/
noncomputable def seqHeight (a b : ℕ → ℝ) : ℝ :=
  ∑' i : ℕ, (i : ℝ) * (a i - b i)

/-- The level boundaries: `λ_{2m}(u) = (1+u)^m (1+2u)` and
`λ_{2m+1}(u) = (1+u)^m (1+2u+2u²)` (`packLam_even`, `packLam_odd`). -/
noncomputable def packLam (l : ℕ) (u : ℝ) : ℝ :=
  (1 + u) ^ (l / 2) * (1 + 2 * u + 2 * ((l % 2 : ℕ) : ℝ) * u ^ 2)

/-- `(q, u)` lies on level `l`: `λ_l(u) ≤ 1/q ≤ λ_{l+1}(u)`. -/
def PackLevel (l : ℕ) (q u : ℝ) : Prop :=
  q * packLam l u ≤ 1 ∧ 1 ≤ q * packLam (l + 1) u

/-- The packed height on level `l` ([BFT95, (2.9)–(2.10)], ACPP (A.2)): on level `2m`
(case (ii), `k = m + 1`) it is `k + 3/2 - q(1+u)^{k-1}(4u² + 5u + 2)/(2u)`, and on level
`2m + 1` (case (i), `k = m + 2`) it is `k + 1 - q(1+u)^{k+1}/u` (`packPhi_even`,
`packPhi_odd`). -/
noncomputable def packPhi (l : ℕ) (q u : ℝ) : ℝ :=
  if l % 2 = 0 then
    ((l / 2 : ℕ) : ℝ) + 5 / 2 - q * ((1 + u) ^ (l / 2) * (4 * u ^ 2 + 5 * u + 2)) / (2 * u)
  else ((l / 2 : ℕ) : ℝ) + 3 - q * (1 + u) ^ (l / 2 + 3) / u

/-! ### The level boundaries -/

theorem packLam_even (m : ℕ) (u : ℝ) : packLam (2 * m) u = (1 + u) ^ m * (1 + 2 * u) := by
  have h1 : 2 * m / 2 = m := by omega
  have h2 : 2 * m % 2 = 0 := by omega
  simp [packLam, h1, h2]

theorem packLam_odd (m : ℕ) (u : ℝ) :
    packLam (2 * m + 1) u = (1 + u) ^ m * (1 + 2 * u + 2 * u ^ 2) := by
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  simp [packLam, h1, h2]

theorem packPhi_even (m : ℕ) (q u : ℝ) :
    packPhi (2 * m) q u =
      m + 5 / 2 - q * ((1 + u) ^ m * (4 * u ^ 2 + 5 * u + 2)) / (2 * u) := by
  have h1 : 2 * m / 2 = m := by omega
  have h2 : 2 * m % 2 = 0 := by omega
  simp [packPhi, h1, h2]

theorem packPhi_odd (m : ℕ) (q u : ℝ) :
    packPhi (2 * m + 1) q u = m + 3 - q * (1 + u) ^ (m + 3) / u := by
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  simp [packPhi, h1, h2]

theorem continuous_packLam (l : ℕ) : Continuous (packLam l) := by
  unfold packLam
  fun_prop

/-- `λ_l(u) < λ_{l+1}(u)` for `u > 0`. -/
theorem packLam_lt_succ {u : ℝ} (hu : 0 < u) (l : ℕ) : packLam l u < packLam (l + 1) u := by
  have hX : 0 < (1 + u) ^ (l / 2) := pow_pos (by linarith) _
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' l
  · rw [packLam_even, packLam_odd]
    have hX' : 0 < (1 + u) ^ m := pow_pos (by linarith) _
    nlinarith [mul_pos hX' (pow_pos hu 2)]
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, packLam_odd, packLam_even, pow_succ (1 + u) m]
    have hX' : 0 < (1 + u) ^ m := pow_pos (by linarith) _
    nlinarith [mul_pos hX' hu]

theorem packLam_strictMono {u : ℝ} (hu : 0 < u) : StrictMono fun l => packLam l u :=
  strictMono_nat_of_lt_succ (packLam_lt_succ hu)

theorem packLam_le_of_le {u : ℝ} (hu : 0 < u) {l l' : ℕ} (h : l ≤ l') :
    packLam l u ≤ packLam l' u :=
  (packLam_strictMono hu).monotone h

/-- `λ_l` is strictly increasing on `[0, ∞)`. -/
theorem packLam_lt_of_lt (l : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    packLam l u < packLam l v := by
  have h1 : (1 + u) ^ (l / 2) ≤ (1 + v) ^ (l / 2) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : 0 < (1 + v) ^ (l / 2) := pow_pos (by linarith) _
  have hc : (0 : ℝ) ≤ ((l % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : 1 + 2 * u + 2 * ((l % 2 : ℕ) : ℝ) * u ^ 2 <
      1 + 2 * v + 2 * ((l % 2 : ℕ) : ℝ) * v ^ 2 := by
    have : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu huv.le 2
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  unfold packLam
  calc (1 + u) ^ (l / 2) * (1 + 2 * u + 2 * ((l % 2 : ℕ) : ℝ) * u ^ 2)
      ≤ (1 + v) ^ (l / 2) * (1 + 2 * u + 2 * ((l % 2 : ℕ) : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ < (1 + v) ^ (l / 2) * (1 + 2 * v + 2 * ((l % 2 : ℕ) : ℝ) * v ^ 2) :=
        mul_lt_mul_of_pos_left h3 h2

theorem packLam_le_of_le' (l : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    packLam l u ≤ packLam l v := by
  rcases huv.lt_or_eq with h | h
  · exact (packLam_lt_of_lt l hu h).le
  · rw [h]

/-- The intermediate value theorem for the level boundaries. -/
theorem exists_packLam_eq_one {l : ℕ} {q u v : ℝ} (huv : u ≤ v)
    (hu : q * packLam l u ≤ 1) (hv : 1 ≤ q * packLam l v) :
    ∃ w ∈ Set.Icc u v, q * packLam l w = 1 := by
  have hc : ContinuousOn (fun s => q * packLam l s) (Set.Icc u v) :=
    (continuous_const.mul (continuous_packLam l)).continuousOn
  obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc huv hc ⟨hu, hv⟩
  exact ⟨w, hw, hw'⟩

/-- Every `(q, u)` with `q > 0`, `u > 0` and `q λ_0(u) ≤ 1` lies on some level. -/
theorem exists_packLevel {q u : ℝ} (hq : 0 < q) (hu : 0 < u) (h0 : q * packLam 0 u ≤ 1) :
    ∃ l, PackLevel l q u := by
  classical
  have hex : ∃ n, 1 ≤ q * packLam (n + 1) u := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (q * u))
    refine ⟨2 * m + 1, ?_⟩
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, packLam_even]
    have hb : 1 + ((m + 1 : ℕ) : ℝ) * u ≤ (1 + u) ^ (m + 1) :=
      one_add_mul_le_pow (by linarith) _
    push_cast at hb
    rw [div_lt_iff₀ (mul_pos hq hu)] at hm
    have hX : 0 ≤ (1 + u) ^ (m + 1) := pow_nonneg (by linarith) _
    calc (1 : ℝ) ≤ q * (1 + ((m : ℝ) + 1) * u) := by nlinarith
      _ ≤ q * (1 + u) ^ (m + 1) := mul_le_mul_of_nonneg_left hb hq.le
      _ ≤ q * ((1 + u) ^ (m + 1) * (1 + 2 * u)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hX (by linarith)) hq.le
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]
    exact h0
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
    exact (not_le.mp hmin).le

/-- The packed heights of two adjacent levels agree on their common boundary (the
continuity in [BFT95, §2]). -/
theorem packPhi_succ_of_eq {l : ℕ} {q u : ℝ} (hu : 0 < u) (h : q * packLam (l + 1) u = 1) :
    packPhi (l + 1) q u = packPhi l q u := by
  have hu' : u ≠ 0 := hu.ne'
  rw [← sub_eq_zero]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' l
  · rw [packLam_odd] at h
    rw [packPhi_odd, packPhi_even]
    have e : (m + 3 - q * (1 + u) ^ (m + 3) / u) -
        (m + 5 / 2 - q * ((1 + u) ^ m * (4 * u ^ 2 + 5 * u + 2)) / (2 * u)) =
        (1 - q * ((1 + u) ^ m * (1 + 2 * u + 2 * u ^ 2))) / 2 := by
      field_simp
      ring
    rw [e, h, sub_self, zero_div]
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, packLam_even] at h
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, packPhi_even, packPhi_odd]
    have e : ((m + 1 : ℕ) + 5 / 2 - q * ((1 + u) ^ (m + 1) * (4 * u ^ 2 + 5 * u + 2)) / (2 * u)) -
        (m + 3 - q * (1 + u) ^ (m + 3) / u) =
        (1 - q * ((1 + u) ^ (m + 1) * (1 + 2 * u))) / 2 := by
      push_cast
      field_simp
      ring
    rw [e, h, sub_self, zero_div]

/-! ### The height formulas -/

/-- `u² ∑_{j<k} (j+1)(1+u)^j = 1 + (1+u)^k (ku - 1)`. -/
theorem sum_range_succ_mul_pow_eq (u : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * u ^ 2 * (1 + u) ^ j =
      1 + (1 + u) ^ k * (k * u - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- `u ∑_{j<k} (1+u)^j = (1+u)^k - 1`. -/
theorem sum_range_mul_pow_eq (u : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, u * (1 + u) ^ j = (1 + u) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_Icc_one_eq (f : ℕ → ℝ) :
    ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, f i = ∑ j ∈ Finset.range k, f (j + 1)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_eq f k, Finset.sum_range_succ]

/-- `∑_{i≥1} i b_i = q/u` for `b_i = qu(1-u)^{i-1}`. -/
theorem hasSum_mul_geom {q u : ℝ} {b : ℕ → ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hb : ∀ i, 1 ≤ i → b i = q * u * (1 - u) ^ (i - 1)) :
    HasSum (fun i : ℕ => (i : ℝ) * b i) (q / u) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have hr : ‖(1 - u : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have h3 := ((hasSum_coe_mul_geometric_of_norm_lt_one hr).add
    (hasSum_geometric_of_lt_one (r := 1 - u) (by linarith) (by linarith))).mul_left (q * u)
  convert h3 using 1
  · funext n
    rw [hb (n + 1) (by omega), Nat.add_sub_cancel]
    push_cast
    ring
  · rw [show (1 : ℝ) - (1 - u) = u by ring]
    field_simp
    ring

/-- **The height formulas** [BFT95, (2.7)–(2.10)], ACPP (A.2): a packed pair with parameters
`(q, u)` lies on a level `l` of `(q, u)`, and its height is `packPhi l q u`. -/
theorem IsPacked.exists_level {q u : ℝ} {a b : ℕ → ℝ} (h : IsPacked q u a b) :
    ∃ l, PackLevel l q u ∧ seqHeight a b = packPhi l q u := by
  obtain ⟨hq, hu0, hu1, -, k, hk, hb, ha, hsum, hzero, hcase⟩ := h
  have hu' : u ≠ 0 := hu0.ne'
  have hA : HasSum (fun i : ℕ => (i : ℝ) * a i)
      (∑ i ∈ Finset.range (k + 3), (i : ℝ) * a i) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [Finset.mem_range, not_lt] at hi
      rw [hzero i (by omega), mul_zero]
  have hH : seqHeight a b = (∑ i ∈ Finset.range (k + 3), (i : ℝ) * a i) - q / u := by
    unfold seqHeight
    simp_rw [mul_sub]
    exact (hA.sub (hasSum_mul_geom hu0 hu1 hb)).tsum_eq
  have ha' : ∀ j, j < k → a (j + 1) = q * u * (1 + u) ^ j := fun j hj => by
    rw [ha (j + 1) (by omega) (by omega), Nat.add_sub_cancel]
  have hS0 : ∑ i ∈ Finset.Icc 1 k, a i = q * ((1 + u) ^ k - 1) := by
    rw [sum_Icc_one_eq, ← sum_range_mul_pow_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by
      rw [ha' j (Finset.mem_range.mp hj)]
      ring
  have hS1 : u * ∑ i ∈ Finset.range (k + 1), (i : ℝ) * a i =
      q * (1 + (1 + u) ^ k * (k * u - 1)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [← sum_range_succ_mul_pow_eq, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by
      rw [ha' j (Finset.mem_range.mp hj)]
      push_cast
      ring
  have hsplit : ∑ i ∈ Finset.range (k + 3), (i : ℝ) * a i =
      ∑ i ∈ Finset.range (k + 1), (i : ℝ) * a i + (k + 1) * a (k + 1) +
        (k + 2) * a (k + 2) := by
    rw [show k + 3 = k + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    ring
  have huH : u * seqHeight a b =
      u * ∑ i ∈ Finset.range (k + 1), (i : ℝ) * a i + u * ((k + 1) * a (k + 1)) +
        u * ((k + 2) * a (k + 2)) - q := by
    rw [hH, hsplit]
    field_simp
  rw [hS0] at hsum
  rcases hcase with ⟨hk2, hz, hr1, hr2⟩ | ⟨hii, hr1, hr2⟩
  · -- Case (i), `k = m + 2`: level `2m + 1`.
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hak : a (m + 2) = q * u * ((1 + u) ^ m * (1 + u)) := by
      rw [ha (m + 2) (by omega) le_rfl, show m + 2 - 1 = m + 1 by omega, pow_succ]
    set X := (1 + u) ^ m with hXdef
    have hX : 0 < X := pow_pos (by linarith) _
    have hak0 : 0 < a (m + 2) := by
      rw [hak]
      have : 0 < 1 + u := by linarith
      positivity
    have hpow : (1 + u) ^ (m + 2) = X * (1 + u) ^ 2 := by rw [pow_add]
    rw [hz, add_zero, hpow] at hsum
    have hr1' := (div_le_div_iff₀ (by linarith) hak0).mp hr1
    have hr2' := (div_le_one₀ hak0).mp hr2
    rw [hak, hsum] at hr1' hr2'
    refine ⟨2 * m + 1, ⟨?_, ?_⟩, ?_⟩
    · rw [packLam_odd]
      have h1 : (1 + u) * (q * (X * (1 + 2 * u + 2 * u ^ 2))) ≤ (1 + u) * 1 := by
        nlinarith [hr1']
      exact le_of_mul_le_mul_left h1 (by linarith)
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, packLam_even, pow_succ]
      nlinarith [hr2']
    · apply mul_left_cancel₀ hu'
      rw [huH, hS1, hz, hsum, packPhi_odd, hpow]
      field_simp
      push_cast
      ring
  · -- Case (ii), `k = m + 1`: level `2m`.
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hak : a (m + 1) = q * u * (1 + u) ^ m := by
      rw [ha (m + 1) (by omega) le_rfl, Nat.add_sub_cancel]
    set X := (1 + u) ^ m with hXdef
    have hX : 0 < X := pow_pos (by linarith) _
    have hak0 : 0 < a (m + 1) := by
      rw [hak]
      positivity
    have hpow : (1 + u) ^ (m + 1) = X * (1 + u) := pow_succ _ _
    rw [hpow] at hsum
    have hr1' := (one_le_div₀ hak0).mp hr1
    have hr2' := (div_le_iff₀ hak0).mp hr2
    rw [hak] at hr1' hr2' hii
    refine ⟨2 * m, ⟨?_, ?_⟩, ?_⟩
    · rw [packLam_even]
      nlinarith [hr1', hsum, hii]
    · rw [packLam_odd]
      nlinarith [hr2', hsum, hii]
    · apply mul_left_cancel₀ hu'
      rw [huH, hS1, packPhi_even, hpow]
      have e : u * (m + 5 / 2 - q * (X * (4 * u ^ 2 + 5 * u + 2)) / (2 * u)) =
          u * (m + 5 / 2) - q * (X * (4 * u ^ 2 + 5 * u + 2)) / 2 := by
        field_simp
      rw [e]
      push_cast
      linear_combination (u * (2 * m + 5) / 2) * hsum + (-u / 2) * hii

end PosetSharedMiddle
