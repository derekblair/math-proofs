import MathProofs.PosetSharedMiddle.ACPP.BrunnMinkowski
import MathProofs.PosetSharedMiddle.ACPP.StronglyIsomorphic

/-!
# Minkowski's quadratic inequality from Brunn–Minkowski, and what remains

For convex bodies `K, L ⊂ ℝⁿ` (`n ≥ 2`, `K` with nonempty interior) and reals `V_i` with
`vol(aK + bL) = ∑_{i=0}^{n} C(n, i) a^{n-i} b^i V_i` for all `a, b > 0`:

* `minkowskiQuadratic`: `V_0 V_2 ≤ V_1²`;
* `minkowskiQuadratic_symm`: `V_{n-2} V_n ≤ V_{n-1}²` (if `L` has nonempty interior).

These are the inequalities `V_{i-1} V_{i+1} ≤ V_i²` of `AlexandrovFenchelStronglyIsomorphic` for
`i = 1` and `i = n - 1` (`mul_le_sq_of_first_or_last`), so that hypothesis is equivalent to
`AlexandrovFenchelStronglyIsomorphicInner`, the same statement for `2 ≤ i ≤ n - 2` only:
`alexandrovFenchelStronglyIsomorphic_of_inner` and `AlexandrovFenchelStronglyIsomorphic.inner`.
For `n ≤ 3` there is no such `i`: all the inequalities hold for any two convex bodies with
nonempty interior (`mul_le_sq_of_le_three`). By Minkowski's theorem for two polytopes
(`MixedVolume.lean`), `AlexandrovFenchelStronglyIsomorphicInner` is equivalent to the same
inequalities for the mixed volumes (`AlexandrovFenchelMixedVolumeInner`).

## Proof

`P(t) = ∑_{i=0}^{n} C(n, i) tⁱ V_i` (`binomPoly n V`) is `vol(K + tL)` for `t > 0`, which is
positive. For `s, u > 0` and `0 < θ < 1`,
`(1 - θ)(K + sL) + θ(K + uL) = K + ((1 - θ)s + θu)L` because `K` and `L` are convex, so the
Brunn–Minkowski inequality (`brunnMinkowski`, `BrunnMinkowski.lean`) makes `P^{1/n}` concave on
`(0, ∞)`. A polynomial `P` positive on `(0, ∞)` with `P^{1/n}` concave there satisfies
`V_0 V_2 ≤ V_1²` (`binomPoly_mul_le_sq`): if `V_0 > 0`, let `α = V_0^{1/n}`; letting the left
end of a chord tend to `0` shows that the chord from `(0, α)` to `(u, P(u)^{1/n})` lies below
`P^{1/n}`; comparing the coefficients of `t` in `P(t)` and in the `n`-th power of the chord
gives `P(u)^{1/n} ≤ α + γu` with `γ = V_1 / α^{n-1}`; and comparing the coefficients of `u²` in
`(α + γu)ⁿ` and `P(u)` gives `V_2 ≤ α^{n-2} γ² = V_1² / V_0`. The coefficient comparisons are
`nonneg_of_binomPoly_nonneg`. Exchanging `K` and `L` replaces `V_i` by `V_{n-i}`.

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §6.5,
proof of Lemma 6.17: "First, observe that the Brunn–Minkowski inequality implies the
Alexandrov–Fenchel inequality in the plane. Indeed, let `A, B ⊂ ℝ²` be convex polygons. Then:
(6.13) `area(λA + µB) =(6.1) λ² V(A, A) + 2λµ V(A, B) + µ² V(B, B)`. On the other hand,
(6.14) `[√area(λA) + √area(µB)]² = λ² area(A) + 2λµ √(area(A) area(B)) + µ² area(B)`. Taking
the difference of (6.13) and (6.14) and applying Theorem 6.16, we conclude that
(6.15) `V(A, B)² ≥ V(A, A) V(B, B)`, as desired."

[SvH19] Y. Shenfeld, R. van Handel, *Mixed volumes and the Bochner method*,
arXiv:1811.08710v4, §1, p. 2: "The cases `n = 2, 3` are special in that they can be derived
from the Brunn-Minkowski inequality, as was already shown by Minkowski himself [15, p. 261].
However, this approach only yields special cases of Theorem 1.1 in higher dimension." Proof of
Theorem 5.2: "For `n = 2`, the Alexandrov-Fenchel inequality `V(K, L)² ≥ V(K, K) V(L, L)`
follows easily from the Brunn-Minkowski theorem [16, Theorem 7.2.1]."

[SvH22] Y. Shenfeld, R. van Handel, *The extremals of the Alexandrov–Fenchel inequality for
convex polytopes*, arXiv:2011.04059v2, §14, on the extremals of
`Vₙ(K, L, C)² ≥ Vₙ(K, K, C) Vₙ(L, L, C)` for `C = (M, …, M, C_{m+1}, …, C_{n-2})` with `m`
copies of `M` (14.1), of the case `m = n - 2`: "The latter case, known as Minkowski’s quadratic
inequality".

## From the sources to Lean

With `V_i = V(K[n - i], L[i])` (`AlexandrovFenchel.lean`), `V_0 V_2 ≤ V_1²` is
`V(K, L, K[n-2])² ≥ V(K, K, K[n-2]) V(L, L, K[n-2])`, Minkowski's quadratic inequality with
`M = K`, and `V_{n-2} V_n ≤ V_{n-1}²` is the case `M = L`. For `n = 2` the first is (6.15) of
[CP22] with `A = K`, `B = L`. Like Lemma 6.17, the proof applies the Brunn–Minkowski inequality
to Minkowski combinations of `K` and `L`; in place of the difference of the quadratics (6.13)
and (6.14), it compares the low-order coefficients of the volume polynomial with those of powers
of linear functions, which works for every `n ≥ 2`. `mul_le_sq_of_le_three` is the case of two
bodies of the first sentence quoted from [SvH19], for bodies with nonempty interior. As in
`AlexandrovFenchelStronglyIsomorphic`, `V` is any sequence whose polynomial is the volume of
`aK + bL`. `MixedVolume.lean` defines the mixed volumes of two polytopes and identifies such a
sequence with them.
-/

namespace PosetSharedMiddle

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

/-- `P(t) = ∑_{i=0}^{n} C(n, i) tⁱ V_i`, the volume `vol(K + tL)` of
`AlexandrovFenchelStronglyIsomorphic`. -/
def binomPoly (n : ℕ) (V : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * t ^ i * V i

theorem binomPoly_zero (n : ℕ) (V : ℕ → ℝ) : binomPoly n V 0 = V 0 := by
  rw [binomPoly, Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem continuous_binomPoly (n : ℕ) (V : ℕ → ℝ) : Continuous (binomPoly n V) := by
  unfold binomPoly
  fun_prop

theorem binomPoly_sub (n : ℕ) (V W : ℕ → ℝ) (t : ℝ) :
    binomPoly n V t - binomPoly n W t = binomPoly n (fun i => V i - W i) t := by
  simp only [binomPoly, ← Finset.sum_sub_distrib, mul_sub]

/-- The binomial theorem: `(α + ct)ⁿ = P(t)` for `V_i = α^{n-i} cⁱ`. -/
theorem add_mul_pow_eq_binomPoly (n : ℕ) (α c t : ℝ) :
    (α + c * t) ^ n = binomPoly n (fun i => α ^ (n - i) * c ^ i) t := by
  rw [add_comm, add_pow, binomPoly]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- If `P(t) = ∑_{i=0}^{n} C(n, i) tⁱ V_i ≥ 0` for `0 < t < ε`, and `V_j = 0` for `j < k ≤ n`,
then `V_k ≥ 0`: `P(t) / tᵏ` is a polynomial with value `C(n, k) V_k` at `0`. -/
theorem nonneg_of_binomPoly_nonneg {n k : ℕ} (hk : k ≤ n) {V : ℕ → ℝ}
    (hV : ∀ j < k, V j = 0) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t, 0 < t → t < ε → 0 ≤ binomPoly n V t) : 0 ≤ V k := by
  set Q : ℝ → ℝ := fun t => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * t ^ (i - k) * V i
    with hQ_def
  have hQ : ∀ t, binomPoly n V t = t ^ k * Q t := by
    intro t
    rw [binomPoly, hQ_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_or_ge i k with hik | hik
    · simp [hV i hik]
    · rw [show t ^ i = t ^ k * t ^ (i - k) by rw [← pow_add, Nat.add_sub_cancel' hik]]
      ring
  have hQ0 : Q 0 = (n.choose k : ℝ) * V k := by
    rw [hQ_def]
    dsimp only
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      rcases lt_or_gt_of_ne hik with h' | h'
      · simp [hV i h']
      · simp [Nat.sub_ne_zero_of_lt h']
    · intro hk'
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hk'
  have hQc : Continuous Q := by
    rw [hQ_def]
    fun_prop
  have hQnn : 0 ≤ Q 0 := by
    refine ge_of_tendsto (hQc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    have h1 := h t ht.1 ht.2
    rw [hQ] at h1
    exact nonneg_of_mul_nonneg_right h1 (pow_pos ht.1 k)
  rw [hQ0] at hQnn
  exact nonneg_of_mul_nonneg_right hQnn (Nat.cast_pos.2 (Nat.choose_pos hk))

/-- **Minkowski's quadratic inequality from concavity.** If `n ≥ 2`,
`P(t) = ∑_{i=0}^{n} C(n, i) tⁱ V_i` is positive on `(0, ∞)`, and `P^{1/n}` is concave there,
then `V_0 V_2 ≤ V_1²`. -/
theorem binomPoly_mul_le_sq {n : ℕ} (hn : 2 ≤ n) {V : ℕ → ℝ}
    (hpos : ∀ t, 0 < t → 0 < binomPoly n V t)
    (hconc : ConcaveOn ℝ (Ioi 0) fun t => binomPoly n V t ^ (n : ℝ)⁻¹) :
    V 0 * V 2 ≤ V 1 ^ 2 := by
  set P := binomPoly n V with hP_def
  have hn0 : n ≠ 0 := by omega
  have hp : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have hPc : Continuous P := continuous_binomPoly n V
  have hP0 : P 0 = V 0 := binomPoly_zero n V
  have hV0 : 0 ≤ V 0 := by
    rw [← hP0]
    refine ge_of_tendsto (hPc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (hpos t ht).le
  rcases hV0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact sq_nonneg _
  set α := V 0 ^ (n : ℝ)⁻¹ with hα_def
  have hα : 0 < α := Real.rpow_pos_of_pos h0 _
  have hαn : α ^ n = V 0 := Real.rpow_inv_natCast_pow h0.le hn0
  -- the chord of `P^{1/n}` from `(0, α)` to `(u, P(u)^{1/n})` lies below the graph
  have hchord : ∀ u t, 0 < t → t < u →
      (1 - t / u) * α + t / u * P u ^ (n : ℝ)⁻¹ ≤ P t ^ (n : ℝ)⁻¹ := by
    intro u t ht htu
    have hu : 0 < u := ht.trans htu
    have hd : ContinuousAt (fun s : ℝ => (t - s) / (u - s)) 0 :=
      (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by simp [hu.ne'])
    have hr : ContinuousAt (fun s => P s ^ (n : ℝ)⁻¹) 0 :=
      (Real.continuousAt_rpow_const _ _ (Or.inr hp.le)).comp hPc.continuousAt
    have hcont : ContinuousAt (fun s => (1 - (t - s) / (u - s)) * P s ^ (n : ℝ)⁻¹ +
        (t - s) / (u - s) * P u ^ (n : ℝ)⁻¹) 0 :=
      ((continuousAt_const.sub hd).mul hr).add (hd.mul continuousAt_const)
    have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [sub_zero, hP0, ← hα_def] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    have hus : 0 < u - s := by linarith [hs.2]
    have hθ0 : 0 ≤ (t - s) / (u - s) := div_nonneg (by linarith [hs.2]) hus.le
    have hθ1 : (t - s) / (u - s) ≤ 1 := (div_le_one hus).2 (by linarith)
    have h := hconc.2 (show s ∈ Ioi (0 : ℝ) from hs.1) (show u ∈ Ioi (0 : ℝ) from hu)
      (sub_nonneg.2 hθ1) hθ0 (sub_add_cancel 1 _)
    have hpt : (1 - (t - s) / (u - s)) * s + (t - s) / (u - s) * u = t := by
      field_simp [hus.ne']
      ring
    simp only [smul_eq_mul, hpt] at h
    exact h
  -- so `P^{1/n}` lies below its tangent at `0`: first-order coefficients of `P(t) - chordⁿ`
  set γ := V 1 / α ^ (n - 1) with hγ_def
  have hαn1 : 0 < α ^ (n - 1) := pow_pos hα _
  have htangent : ∀ u, 0 < u → P u ^ (n : ℝ)⁻¹ ≤ α + γ * u := by
    intro u hu
    set β := P u ^ (n : ℝ)⁻¹ with hβ_def
    set c := (β - α) / u with hc_def
    have hD : ∀ t, 0 < t → t < u →
        0 ≤ binomPoly n (fun i => V i - α ^ (n - i) * c ^ i) t := by
      intro t ht htu
      rw [← binomPoly_sub, ← add_mul_pow_eq_binomPoly, sub_nonneg]
      have hβ : 0 < β := Real.rpow_pos_of_pos (hpos u hu) _
      have heq : α + c * t = (1 - t / u) * α + t / u * β := by
        rw [hc_def]
        field_simp
        ring
      have htu' : t / u < 1 := (div_lt_one hu).2 htu
      have htu0 : 0 < t / u := div_pos ht hu
      have hnn : 0 ≤ α + c * t := by
        rw [heq]
        nlinarith
      calc (α + c * t) ^ n ≤ (P t ^ (n : ℝ)⁻¹) ^ n :=
            pow_le_pow_left₀ hnn (heq ▸ hchord u t ht htu) n
        _ = P t := Real.rpow_inv_natCast_pow (hpos t ht).le hn0
    have h1 := nonneg_of_binomPoly_nonneg (k := 1) (by omega)
      (fun j hj => by
        obtain rfl : j = 0 := by omega
        simp [hαn]) hu hD
    simp only [pow_one] at h1
    have hc : c ≤ γ := by
      rw [hγ_def, le_div_iff₀ hαn1]
      linarith
    have hβeq : β = α + c * u := by
      rw [hc_def]
      field_simp
      ring
    rw [hβeq]
    gcongr
  -- second-order coefficients of `(α + γu)ⁿ - P(u)`
  have hE : ∀ u, 0 < u → u < 1 →
      0 ≤ binomPoly n (fun i => α ^ (n - i) * γ ^ i - V i) u := by
    intro u hu _
    rw [← binomPoly_sub, ← add_mul_pow_eq_binomPoly, sub_nonneg]
    calc P u = (P u ^ (n : ℝ)⁻¹) ^ n := (Real.rpow_inv_natCast_pow (hpos u hu).le hn0).symm
      _ ≤ (α + γ * u) ^ n :=
          pow_le_pow_left₀ (Real.rpow_nonneg (hpos u hu).le _) (htangent u hu) n
  have h2 := nonneg_of_binomPoly_nonneg (k := 2) hn
    (fun j hj => by
      interval_cases j
      · simp [hαn]
      · rw [pow_one, hγ_def, mul_div_cancel₀ _ hαn1.ne', sub_self]) one_pos hE
  have e1 : α ^ (n - 1) = α ^ (n - 2) * α := by
    rw [← pow_succ]
    congr 1
    omega
  have e2 : V 0 = α ^ (n - 2) * α ^ 2 := by
    rw [← hαn, ← pow_add]
    congr 1
    omega
  have hαn2 : 0 < α ^ (n - 2) := pow_pos hα _
  have key : α ^ (n - 2) * γ ^ 2 * V 0 = V 1 ^ 2 := by
    rw [hγ_def, e1, e2]
    field_simp
  nlinarith [mul_nonneg h2 h0.le]

/-- **Minkowski's quadratic inequality** with `M = K`, from the Brunn–Minkowski inequality: for
convex bodies `K, L ⊂ ℝⁿ`, `n ≥ 2`, `K` with nonempty interior, and reals `V_i` with
`vol(aK + bL) = ∑_{i=0}^{n} C(n, i) a^{n-i} b^i V_i` for all `a, b > 0`, `V_0 V_2 ≤ V_1²`. -/
theorem minkowskiQuadratic {n : ℕ} (hn : 2 ≤ n) {K L : Set (Fin n → ℝ)} (hK : IsConvexBody K)
    (hL : IsConvexBody L) (hKi : (interior K).Nonempty) (V : ℕ → ℝ)
    (hV : ∀ a b : ℝ, 0 < a → 0 < b →
      volume (a • K + b • L) =
        ENNReal.ofReal
          (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a ^ (n - i) * b ^ i * V i)) :
    V 0 * V 2 ≤ V 1 ^ 2 := by
  have hvol : ∀ t : ℝ, 0 < t →
      volume ((1 : ℝ) • K + t • L) = ENNReal.ofReal (binomPoly n V t) := by
    intro t ht
    rw [hV 1 t one_pos ht, binomPoly]
    simp
  have hpos : ∀ t : ℝ, 0 < t → 0 < binomPoly n V t := by
    intro t ht
    have h := volume_smul_add_smul_pos hKi hL.1 one_pos t
    rw [hvol t ht] at h
    exact ENNReal.ofReal_pos.1 h
  have hcpt : ∀ t : ℝ, IsCompact ((1 : ℝ) • K + t • L) :=
    fun t => (hK.2.1.smul _).add (hL.2.1.smul _)
  have hne : ∀ t : ℝ, ((1 : ℝ) • K + t • L).Nonempty :=
    fun t => hK.1.smul_set.add hL.1.smul_set
  have hp : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  refine binomPoly_mul_le_sq hn hpos ⟨convex_Ioi 0, ?_⟩
  intro s hs u hu a b ha hb hab
  have hs' : 0 < s := hs
  have hu' : 0 < u := hu
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb'
  · obtain rfl : a = 1 := by linarith
    simp
  obtain rfl : a = 1 - b := by linarith
  have hb1 : b < 1 := by linarith
  have hBM := brunnMinkowski (hcpt s) (hcpt u) (hne s) (hne u) hb' hb1
  have hset : (1 - b) • ((1 : ℝ) • K + s • L) + b • ((1 : ℝ) • K + u • L) =
      (1 : ℝ) • K + ((1 - b) * s + b * u) • L := by
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_add_add_comm,
      ← hK.2.2.add_smul (by linarith) (by linarith),
      ← hL.2.2.add_smul (by nlinarith) (by positivity)]
    congr 2
    ring
  have hm : 0 < (1 - b) * s + b * u := by nlinarith
  rw [hset, hvol _ hm, hvol s hs', hvol u hu',
    ENNReal.ofReal_rpow_of_nonneg (hpos _ hs').le hp,
    ENNReal.ofReal_rpow_of_nonneg (hpos _ hu').le hp,
    ENNReal.ofReal_rpow_of_nonneg (hpos _ hm).le hp,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hb'.le,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (Real.rpow_nonneg (hpos _ hs').le _))
      (mul_nonneg hb'.le (Real.rpow_nonneg (hpos _ hu').le _)),
    ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (hpos _ hm).le _)] at hBM
  exact hBM

/-- **Minkowski's quadratic inequality** with `M = L`: `minkowskiQuadratic` for `L` and `K`,
whose coefficients are `V_{n-i}`. For `L` with nonempty interior, `V_{n-2} V_n ≤ V_{n-1}²`. -/
theorem minkowskiQuadratic_symm {n : ℕ} (hn : 2 ≤ n) {K L : Set (Fin n → ℝ)}
    (hK : IsConvexBody K) (hL : IsConvexBody L) (hLi : (interior L).Nonempty) (V : ℕ → ℝ)
    (hV : ∀ a b : ℝ, 0 < a → 0 < b →
      volume (a • K + b • L) =
        ENNReal.ofReal
          (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a ^ (n - i) * b ^ i * V i)) :
    V (n - 2) * V n ≤ V (n - 1) ^ 2 := by
  have h := minkowskiQuadratic hn hL hK hLi (fun i => V (n - i)) (fun a b ha hb => by
    rw [add_comm, hV b a hb ha]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show n + 1 - 1 - i = n - i by omega, Nat.choose_symm hi', Nat.sub_sub_self hi']
    ring)
  simpa [mul_comm] using h

/-- The inequalities `V_{i-1} V_{i+1} ≤ V_i²` for the first and last indices `i = 1` and
`i = n - 1`, for convex bodies with nonempty interior: `minkowskiQuadratic` and
`minkowskiQuadratic_symm`. -/
theorem mul_le_sq_of_first_or_last {n : ℕ} {K L : Set (Fin n → ℝ)} (hK : IsConvexBody K)
    (hL : IsConvexBody L) (hKi : (interior K).Nonempty) (hLi : (interior L).Nonempty)
    (V : ℕ → ℝ)
    (hV : ∀ a b : ℝ, 0 < a → 0 < b →
      volume (a • K + b • L) =
        ENNReal.ofReal
          (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a ^ (n - i) * b ^ i * V i))
    {i : ℕ} (hi : 1 ≤ i) (hin : i + 1 ≤ n) (hfl : i = 1 ∨ i + 1 = n) :
    V (i - 1) * V (i + 1) ≤ V i ^ 2 := by
  rcases hfl with rfl | hin'
  · exact minkowskiQuadratic (by omega) hK hL hKi V hV
  · have h := minkowskiQuadratic_symm (by omega) hK hL hLi V hV
    rwa [← hin', show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega] at h

/-- **The Alexandrov–Fenchel inequality for two bodies in dimension at most `3`**: for convex
bodies `K, L ⊂ ℝⁿ` with nonempty interior, `n ≤ 3`, and reals `V_i` with
`vol(aK + bL) = ∑_{i=0}^{n} C(n, i) a^{n-i} b^i V_i` for all `a, b > 0`,
`V_{i-1} V_{i+1} ≤ V_i²` for `1 ≤ i ≤ n - 1` (`i = 1` or `i = n - 1`). -/
theorem mul_le_sq_of_le_three {n : ℕ} (hn : n ≤ 3) {K L : Set (Fin n → ℝ)}
    (hK : IsConvexBody K) (hL : IsConvexBody L) (hKi : (interior K).Nonempty)
    (hLi : (interior L).Nonempty) (V : ℕ → ℝ)
    (hV : ∀ a b : ℝ, 0 < a → 0 < b →
      volume (a • K + b • L) =
        ENNReal.ofReal
          (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a ^ (n - i) * b ^ i * V i)) :
    ∀ i, 1 ≤ i → i + 1 ≤ n → V (i - 1) * V (i + 1) ≤ V i ^ 2 :=
  fun _ hi hin => mul_le_sq_of_first_or_last hK hL hKi hLi V hV hi hin (by omega)

/-- **What remains of `AlexandrovFenchelStronglyIsomorphic`**: its inequalities
`V_{i-1} V_{i+1} ≤ V_i²` for `2 ≤ i ≤ n - 2` only; the statement is otherwise identical. The
cases `i = 1` and `i = n - 1` are `minkowskiQuadratic` and `minkowskiQuadratic_symm`
(`alexandrovFenchelStronglyIsomorphic_of_inner`). For `n ≤ 3` there is no such `i`. Not in
Mathlib; a hypothesis here. -/
def AlexandrovFenchelStronglyIsomorphicInner : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ K L : Set (Fin n → ℝ),
    IsPolytope K → IsPolytope L → (interior K).Nonempty → (interior L).Nonempty →
    StronglyIsomorphic K L → ∀ V : ℕ → ℝ,
    (∀ a b : ℝ, 0 < a → 0 < b →
      volume (a • K + b • L) =
        ENNReal.ofReal
          (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a ^ (n - i) * b ^ i * V i)) →
    ∀ i, 2 ≤ i → i + 2 ≤ n → V (i - 1) * V (i + 1) ≤ V i ^ 2

/-- `AlexandrovFenchelStronglyIsomorphicInner` implies `AlexandrovFenchelStronglyIsomorphic`:
the indices `i = 1` and `i = n - 1` are Minkowski's quadratic inequality
(`mul_le_sq_of_first_or_last`). -/
theorem alexandrovFenchelStronglyIsomorphic_of_inner
    (h : AlexandrovFenchelStronglyIsomorphicInner) : AlexandrovFenchelStronglyIsomorphic := by
  intro n hn K L hK hL hKi hLi hKL V hV i hi hin
  by_cases hfl : i = 1 ∨ i + 1 = n
  · exact mul_le_sq_of_first_or_last hK.isConvexBody hL.isConvexBody hKi hLi V hV hi hin hfl
  · exact h n hn K L hK hL hKi hLi hKL V hV i (by omega) (by omega)

/-- `AlexandrovFenchelStronglyIsomorphicInner` is a special case of
`AlexandrovFenchelStronglyIsomorphic`, so the two are equivalent. -/
theorem AlexandrovFenchelStronglyIsomorphic.inner (h : AlexandrovFenchelStronglyIsomorphic) :
    AlexandrovFenchelStronglyIsomorphicInner :=
  fun n hn K L hK hL hKi hLi hKL V hV i hi hin =>
    h n hn K L hK hL hKi hLi hKL V hV i (by omega) (by omega)

end PosetSharedMiddle
