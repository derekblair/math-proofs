import MathProofs.PosetSharedMiddle.ACPP.Pyramid
import MathProofs.PosetSharedMiddle.ACPP.Support
import MathProofs.PosetSharedMiddle.ACPP.MinkowskiQuadratic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Minkowski's theorem for two polytopes, and mixed volumes

**Minkowski's theorem** ([CP22, Thm 6.1]) for two polytopes (`minkowski_volume_smul_add_smul`):
for polytopes `K, L ⊂ ℝⁿ` there are reals `V_i ≥ 0` with
`vol(aK + bL) = ∑_{i=0}^{n} C(n, i) a^{n-i} b^i V_i` for all `a, b > 0`. This is the binomial form
of Theorem 6.1 with `r = 2`, `K₁ = K`, `K₂ = L` and `V_i = V(K[n - i], L[i])`
(`AlexandrovFenchel.lean`). `mixedVolume K L i` is the coefficient `V_i`. The volumes determine
it (`mixedVolume_unique`), and `mixedVolume K K i = vol(K)` (`mixedVolume_self`). Exchanging the
polytopes reflects the index (`mixedVolume_symm`), and translating them leaves it unchanged
(`mixedVolume_add_singleton`). Scaling is homogeneous: `V(rK[n - i], sL[i]) = r^{n-i} s^i
V(K[n - i], L[i])` (`mixedVolume_smul`). Every polytope in `ℝⁿ`, `n ≥ 1`, with `0` in its interior
has a positive multiple of volume one (`exists_unitVolume_smul`).

`AlexandrovFenchelMixedVolumeInner` is `AlexandrovFenchelStronglyIsomorphicInner` stated for the
mixed volumes. By Minkowski's theorem the two are equivalent
(`alexandrovFenchelStronglyIsomorphicInner_iff`). By symmetry it is also equivalent to its lower
half, `AlexandrovFenchelMixedVolumeInnerLower`, with `2 ≤ i` and `2i ≤ n`
(`alexandrovFenchelMixedVolumeInner_of_lower`, `AlexandrovFenchelMixedVolumeInner.lower`). By
translation invariance that is equivalent to its centered restriction
`AlexandrovFenchelMixedVolumeInnerLowerCentered`, for polytopes with `0` in their interiors
(`alexandrovFenchelMixedVolumeInnerLower_of_centered`). By homogeneity that is equivalent to its
restriction `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` to polytopes of volume one
(`alexandrovFenchelMixedVolumeInnerLowerCentered_iff_unitVolume`).

## The proof

The proof is an induction on the dimension, through the decomposition of a convex body into the
pyramids over its faces in [CP22, proof of Lemma 6.7]. [CP22] does not prove Minkowski's theorem;
the textbook proofs it cites ([Sch14, §5.1] and others) were not consulted. The case `n = 0` is
trivial: `ℝ⁰` is a point. For `n = m + 1`, the step is `minkowski_succ_decomposition`, which
resolves `vol(aK + bL)` into a sum over the faces, for given coefficients `W u` of the projected
faces, and `minkowski_succ_of_centered`, which applies it with the coefficients of the induction
hypothesis. `MixedVolumeRecursion.lean` applies the decomposition to the mixed volumes themselves
([CP22, Lemma 6.8]). The steps:

* **Centering.** Translations do not change volumes (`volume_add_singleton`). So translate
  `K = conv A` and `L = conv B` (`A`, `B` finite) to move the centroids of `A` and `B` to `0`
  (`IsPolytope.exists_smul_sub_smul_mem`). Then `0 ∈ K`, `0 ∈ L`, and `-c K ⊆ K`, `-c L ⊆ L`
  for some `c > 0`.
* **The degenerate case.** If `K ∪ L` spans a proper subspace, every `aK + bL` lies in it and has
  volume `0`, and `V = 0`.
* **The nondegenerate case.** Otherwise, for `a, b > 0`, `P = aK + bL` spans `ℝⁿ` and contains
  `0`, so it has nonempty interior (`interior_nonempty_of_span_eq_top`). As `-c P ⊆ P`, `0` is an
  interior point of `P` (`zero_mem_interior_of_neg_smul_mem`).
* **The faces.** The faces `F(P, u) = a F(K, u) + b F(L, u)` (`normalFace_smul_add_smul`) depend on
  `u` only through the pair `(F(K, u), F(L, u))`, and they determine it
  (`normalFace_eq_of_normalFace_smul_add_smul_eq`). A polytope has finitely many faces, so a
  finite set `U` of directions, chosen independently of `a` and `b`, has exactly one direction for
  each face of `P`.
* **The pyramids.** `vol(P) = ∑_{u ∈ U} vol(pyramid F(P, u))` (`volume_eq_sum_volume_pyramid`).
  On `F(P, u)`, `⟨u, ·⟩ = a h_K(u) + b h_L(u) > 0`, so
  `vol(pyramid F(P, u)) = κ_u (a h_K(u) + b h_L(u)) vol_m(a π F(K, u) + b π F(L, u))`
  (`volume_pyramid`). Here `π` deletes a coordinate `j` with `u_j ≠ 0`, and the faces `π F(K, u)`
  and `π F(L, u)` are polytopes in `ℝᵐ`.
* **The induction.** By the induction hypothesis, `vol_m(a π F(K, u) + b π F(L, u))` is a binomial
  form of degree `m` in `a, b` with nonnegative coefficients. Times `a α + b β` with `α, β ≥ 0`, it
  is a binomial form of degree `m + 1` with nonnegative coefficients (`mul_binomForm`). The sum
  over `u ∈ U` is one too.

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §6.1
(statement of Theorem 6.1: `AlexandrovFenchel.lean`): "We will not prove Minkowski's theorem which
is elementary and well presented in a number of textbooks, such as [Ale50, §8.3], [BuZ88, §19.1],
[Sch14, §5.1], and most recently in [HG20, §3.3]." "The coefficients V(K_i1, . . . , K_in) are
called mixed volumes of K_i1, . . . , K_in. They are invariant under translations: V(K1 + a1, . . . ,
Kn + an) = V(K1, . . . , Kn) for every a1, . . . , an ∈ Rn." "Note also that V(K, . . . , K) =
Vol_n(K) for every convex body K ⊂ Rn". §6.2, Lemma 6.7 (cf. [Sch14, Lemma 5.1.1]): `Vol_m(P) =
(1/m) ∑_{i=1}^{d} h_P⟨i⟩ Vol_{m−1}(F⟨i⟩)`, and from its proof: "we may assume that the origin 0 is
contained in the interior of P. Then P is the union of the pyramids conv(F⟨i⟩ ∪ {0}),
1 ≤ i ≤ d, which have disjoint interiors."

[Sch14] R. Schneider, *Convex bodies: the Brunn–Minkowski theory*, 2nd ed., Cambridge University
Press, 2014 (cited by [CP22]; not consulted).

**Homogeneity.** [CP22, §6.1] states the multilinearity of mixed volumes in each argument: "Note
also that V(·) is multilinear : V(λK + λ′K′, K₂, …, Kₙ) = λ V(K, K₂, …, Kₙ) + λ′ V(K′, K₂, …, Kₙ)
for every λ, λ′ > 0." With `λ′ = 1` and `K′ = {0}`, whose term `V({0}, K₂, …, Kₙ)` vanishes by the
translation invariance stated just before, it gives `V(rK, K₂, …, Kₙ) = r V(K, K₂, …, Kₙ)`, and
applied in every argument it gives `V(rK[n - i], sL[i]) = r^{n-i} s^i V(K[n - i], L[i])`. [CP22]
does not single out this consequence. In Lean, `mixedVolume_smul` is read off the volume expansion of the
scaled pair, as `mixedVolume_add_singleton` is. The normalization to volume one is a reduction of
this formalization, not a step of [CP22].
-/

namespace PosetSharedMiddle

open MeasureTheory Set
open scoped Pointwise

/-! ### Binomial forms -/

/-- The binomial form `∑_{i=0}^{n} C(n, i) a^{n-i} b^i V_i` of degree `n` with coefficients
`V`: the right-hand side of Minkowski's theorem for two bodies. -/
def binomForm (n : ℕ) (V : ℕ → ℝ) (a b : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a ^ (n - i) * b ^ i * V i

theorem binomForm_nonneg {n : ℕ} {V : ℕ → ℝ} (hV : ∀ i, 0 ≤ V i) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : 0 ≤ binomForm n V a b :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hV i)

theorem binomForm_zero (n : ℕ) (a b : ℝ) : binomForm n 0 a b = 0 := by
  simp [binomForm]

theorem binomForm_sum {α : Type*} (n : ℕ) (s : Finset α) (V : α → ℕ → ℝ) (a b : ℝ) :
    binomForm n (fun i => ∑ x ∈ s, V x i) a b = ∑ x ∈ s, binomForm n (V x) a b := by
  simp only [binomForm, Finset.mul_sum]
  exact Finset.sum_comm

theorem binomForm_const_mul (n : ℕ) (c : ℝ) (V : ℕ → ℝ) (a b : ℝ) :
    binomForm n (fun i => c * V i) a b = c * binomForm n V a b := by
  simp only [binomForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The coefficients of degree `m + 1` of `(a α + b β) · binomForm m W a b` (`mul_binomForm`):
`((m + 1 - i) α W_i + i β W_{i-1}) / (m + 1)`. -/
noncomputable def binomLift (m : ℕ) (α β : ℝ) (W : ℕ → ℝ) (i : ℕ) : ℝ :=
  (((m + 1 - i : ℕ) : ℝ) * α * W i + (i : ℝ) * β * W (i - 1)) / (m + 1)

theorem binomLift_nonneg {m : ℕ} {α β : ℝ} {W : ℕ → ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hW : ∀ i, 0 ≤ W i) (i : ℕ) : 0 ≤ binomLift m α β W i := by
  have h1 := hW i
  have h2 := hW (i - 1)
  unfold binomLift
  positivity

/-- `(a α + b β) · ∑_{i=0}^{m} C(m, i) a^{m-i} b^i W_i` is the binomial form of degree `m + 1`
with the coefficients `binomLift m α β W`, by `C(m + 1, i) (m + 1 - i) = (m + 1) C(m, i)` and
`C(m + 1, i + 1) (i + 1) = (m + 1) C(m, i)`. -/
theorem mul_binomForm (m : ℕ) (α β : ℝ) (W : ℕ → ℝ) (a b : ℝ) :
    (a * α + b * β) * binomForm m W a b = binomForm (m + 1) (binomLift m α β W) a b := by
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  set g₁ : ℕ → ℝ := fun i => ((m + 1).choose i : ℝ) * a ^ (m + 1 - i) * b ^ i *
      (((m + 1 - i : ℕ) : ℝ) * α * W i) / (m + 1) with hg₁
  set g₂ : ℕ → ℝ := fun i => ((m + 1).choose i : ℝ) * a ^ (m + 1 - i) * b ^ i *
      ((i : ℝ) * β * W (i - 1)) / (m + 1) with hg₂
  have hsplit : binomForm (m + 1) (binomLift m α β W) a b =
      ∑ i ∈ Finset.range (m + 1 + 1), g₁ i + ∑ i ∈ Finset.range (m + 1 + 1), g₂ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg₁, hg₂, binomLift]
    ring
  have h₁ : ∀ i ∈ Finset.range (m + 1),
      g₁ i = a * α * ((m.choose i : ℝ) * a ^ (m - i) * b ^ i * W i) := by
    intro i hi
    have hi : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc : ((m + 1).choose i : ℝ) * ((m + 1 - i : ℕ) : ℝ) = (m.choose i : ℝ) * (m + 1) := by
      exact_mod_cast (Nat.choose_mul_succ_eq m i).symm
    have hp : a ^ (m + 1 - i) = a ^ (m - i) * a := by
      rw [← pow_succ]
      congr 1
      omega
    simp only [hg₁]
    rw [hp, div_eq_iff hm]
    linear_combination (a ^ (m - i) * a * b ^ i * α * W i) * hc
  have h₂ : ∀ k ∈ Finset.range (m + 1),
      g₂ (k + 1) = b * β * ((m.choose k : ℝ) * a ^ (m - k) * b ^ k * W k) := by
    intro k _
    have hc : ((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (m + 1) * (m.choose k : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
    simp only [hg₂]
    rw [show m + 1 - (k + 1) = m - k by omega, show k + 1 - 1 = k by omega, pow_succ b k]
    push_cast
    rw [div_eq_iff hm]
    linear_combination (a ^ (m - k) * b ^ k * b * β * W k) * hc
  have hg₁top : g₁ (m + 1) = 0 := by simp [hg₁]
  have hg₂0 : g₂ 0 = 0 := by simp [hg₂]
  rw [hsplit, Finset.sum_range_succ g₁, Finset.sum_range_succ' g₂, hg₁top, hg₂0, add_zero,
    add_zero, Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, binomForm, add_mul,
    Finset.mul_sum, Finset.mul_sum]

/-! ### Centering -/

/-- **A polytope contains a scaled reflection of itself about an inner point.** For a polytope
`K = conv A`, the centroid `p` of the `N` points of `A` and `c = 1 / N`,
`(1 + c) p - c x = p - c (x - p) ∈ K` for every `x ∈ K`. For `x ∈ A` it is the convex
combination of the points of `A` with the weights `(N + 1) / N²` and, at `x`, `1 / N²`. -/
theorem IsPolytope.exists_smul_sub_smul_mem {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    (hK : IsPolytope K) : ∃ p ∈ K, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, (1 + c) • p - c • x ∈ K := by
  classical
  obtain ⟨A, hA, hne, rfl⟩ := hK
  set s := hA.toFinset with hs
  set N : ℝ := (s.card : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]
    exact_mod_cast (hA.toFinset_nonempty.mpr hne).card_pos
  have hmem : ∀ y ∈ s, y ∈ convexHull ℝ A := fun y hy =>
    subset_convexHull ℝ A (hA.mem_toFinset.mp hy)
  set p : ι → ℝ := ∑ y ∈ s, N⁻¹ • y with hp
  have hsum : ∑ _y ∈ s, N⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← hN, mul_inv_cancel₀ hNpos.ne']
  have hpK : p ∈ convexHull ℝ A :=
    (convex_convexHull ℝ A).sum_mem (fun _ _ => inv_nonneg.mpr hNpos.le) hsum hmem
  refine ⟨p, hpK, N⁻¹, inv_pos.mpr hNpos, ?_⟩
  have hA' : ∀ x ∈ A, (1 + N⁻¹) • p - N⁻¹ • x ∈ convexHull ℝ A := by
    intro x hx
    have hxs : x ∈ s := hA.mem_toFinset.mpr hx
    set w : (ι → ℝ) → ℝ := fun y => (1 + N⁻¹) * N⁻¹ - if y = x then N⁻¹ else 0 with hw
    have hw0 : ∀ y ∈ s, 0 ≤ w y := by
      intro y _
      simp only [hw]
      split_ifs
      · have h : (1 + N⁻¹) * N⁻¹ - N⁻¹ = N⁻¹ * N⁻¹ := by ring
        rw [h]
        positivity
      · rw [sub_zero]
        positivity
    have hw1 : ∑ y ∈ s, w y = 1 := by
      simp only [hw, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq',
        hxs, ite_true, ← hN]
      field_simp
      ring
    have hwz : ∑ y ∈ s, w y • y = (1 + N⁻¹) • p - N⁻¹ • x := by
      have e : ∑ y ∈ s, w y • y =
          ∑ y ∈ s, ((1 + N⁻¹) * N⁻¹) • y - ∑ y ∈ s, (if y = x then N⁻¹ • y else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hw, sub_smul]
        split_ifs <;> simp
      rw [e, Finset.sum_ite_eq' s x, hp, ← Finset.smul_sum, ← Finset.smul_sum, smul_smul]
      simp [hxs]
    rw [← hwz]
    exact (convex_convexHull ℝ A).sum_mem hw0 hw1 hmem
  have hconv : Convex ℝ {x : ι → ℝ | (1 + N⁻¹) • p - N⁻¹ • x ∈ convexHull ℝ A} := by
    intro x hx y hy t u ht hu htu
    have h := convex_convexHull ℝ A hx hy ht hu htu
    have hu' : u = 1 - t := by linarith
    subst hu'
    show (1 + N⁻¹) • p - N⁻¹ • (t • x + (1 - t) • y) ∈ convexHull ℝ A
    convert h using 1
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact fun x hx => convexHull_min hA' hconv hx

/-- If `-c x ∈ K` for all `x ∈ K`, `0 ∈ K` and `K` is convex, then `-c' x ∈ K` for all `x ∈ K`
and `0 ≤ c' ≤ c`. -/
theorem neg_smul_mem_of_le {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) {c c' : ℝ} (hc : 0 < c) (hc' : 0 ≤ c') (hcc : c' ≤ c)
    (h : ∀ x ∈ K, -(c • x) ∈ K) {x : E} (hx : x ∈ K) : -(c' • x) ∈ K := by
  have hmem := hK.smul_mem_of_zero_mem h0 (h x hx)
    ⟨div_nonneg hc' hc.le, div_le_one_of_le₀ hcc hc.le⟩
  rwa [smul_neg, smul_smul, div_mul_cancel₀ c' hc.ne'] at hmem

/-- If `P` is convex with nonempty interior and `-c P ⊆ P` for some `c > 0`, then `0` is an
interior point of `P`: for `z ∈ int P`, `0 = (c / (1 + c)) z + (1 / (1 + c)) (-c z)`. -/
theorem zero_mem_interior_of_neg_smul_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex ℝ P) (hint : (interior P).Nonempty) {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ P, -(c • x) ∈ P) : (0 : E) ∈ interior P := by
  obtain ⟨z, hz⟩ := hint
  have h1c : 0 < 1 + c := by linarith
  have hmem := hP.combo_interior_self_mem_interior hz (h z (interior_subset hz))
    (div_pos hc h1c) (div_nonneg zero_le_one h1c.le)
    (by rw [← add_div, add_comm c 1, div_self h1c.ne'])
  convert hmem using 1
  rw [smul_neg, smul_smul, div_mul_eq_mul_div, one_mul, add_neg_cancel]

/-- A convex set `P ∋ 0` that spans a finite-dimensional space has nonempty interior. -/
theorem interior_nonempty_of_span_eq_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex ℝ P) (h0 : (0 : E) ∈ P)
    (hspan : Submodule.span ℝ P = ⊤) : (interior P).Nonempty := by
  rw [hP.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨0, h0⟩,
    vectorSpan_eq_span_vsub_set_right ℝ h0]
  simpa using hspan

/-- Translating a polytope gives a polytope. -/
theorem IsPolytope.add_singleton {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} (hK : IsPolytope K)
    (v : ι → ℝ) : IsPolytope (K + {v}) := by
  have h := hK.smul_add_smul
    (⟨{v}, finite_singleton v, singleton_nonempty v, (convexHull_singleton v).symm⟩ :
      IsPolytope {v}) 1 1
  simpa only [one_smul] using h

/-- Translations do not change volumes. -/
theorem volume_add_singleton {n : ℕ} (S : Set (Fin n → ℝ)) (v : Fin n → ℝ) :
    volume (S + {v}) = volume S := by
  rw [Set.add_singleton, Set.image_add_right, measure_preimage_add_right]

/-- Translation translates each normal face: `F(K + p, u) = F(K, u) + p`. -/
theorem normalFace_add_singleton {ι : Type*} [Fintype ι] (K : Set (ι → ℝ))
    (u p : ι → ℝ) : normalFace (K + {p}) u = normalFace K u + {p} := by
  ext z
  simp only [Set.add_singleton, Set.mem_image, normalFace, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hmax⟩
    refine ⟨x, ⟨hx, fun y hy => ?_⟩, rfl⟩
    have h := hmax (y + p) ⟨y, hy, rfl⟩
    simp only [dotProduct_add] at h ⊢
    linarith
  · rintro ⟨x, ⟨hx, hmax⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h := hmax y hy
    simp only [dotProduct_add]
    linarith

/-- Translations preserve strong isomorphism: translated faces have the same `vectorSpan`. -/
theorem StronglyIsomorphic.add_singleton {ι : Type*} [Fintype ι]
    {K L : Set (ι → ℝ)} (h : StronglyIsomorphic K L) (p q : ι → ℝ) :
    StronglyIsomorphic (K + {p}) (L + {q}) := by
  intro u hu
  rw [normalFace_add_singleton, normalFace_add_singleton]
  have hK : normalFace K u + {p} = p +ᵥ normalFace K u := by
    simp only [Set.add_singleton, add_comm]
    rfl
  have hL : normalFace L u + {q} = q +ᵥ normalFace L u := by
    simp only [Set.add_singleton, add_comm]
    rfl
  rw [hK, hL, vectorSpan_vadd, vectorSpan_vadd]
  exact h u hu

/-- If `p` is an interior point of `K`, the origin is an interior point of `K - p`. -/
theorem zero_mem_interior_add_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {p : E} (hp : p ∈ interior K) :
    (0 : E) ∈ interior (K + {-p}) := by
  have h := (Homeomorph.addRight (-p)).image_interior K
  change (fun x => x + -p) '' interior K = interior ((fun x => x + -p) '' K) at h
  rw [Set.add_singleton, ← h]
  exact ⟨p, hp, by simp⟩

/-- `a (K + p) + b (L + q) = (aK + bL) + (a p + b q)`. -/
theorem smul_add_singleton_add_smul_add_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (K L : Set E) (p q : E) :
    a • (K + {p}) + b • (L + {q}) = a • K + b • L + {a • p + b • q} := by
  rw [smul_add, smul_add, Set.smul_set_singleton, Set.smul_set_singleton, add_add_add_comm,
    Set.singleton_add_singleton]

/-! ### Minkowski's theorem -/

/-- **The degenerate case of the induction step of Minkowski's theorem**: if `K ∪ L` spans a
proper subspace of `ℝⁿ`, so does every Minkowski combination `aK + bL`, and it has volume `0`. -/
theorem volume_smul_add_smul_eq_zero_of_span_ne_top {n : ℕ} {K L : Set (Fin n → ℝ)}
    (hspan : Submodule.span ℝ (K ∪ L) ≠ ⊤) (a b : ℝ) :
    volume (a • K + b • L) = 0 := by
  have hsub : a • K + b • L ⊆ (Submodule.span ℝ (K ∪ L) : Set (Fin n → ℝ)) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact add_mem (Submodule.smul_mem _ a (Submodule.subset_span (Or.inl hx)))
      (Submodule.smul_mem _ b (Submodule.subset_span (Or.inr hy)))
  exact measure_mono_null hsub (Measure.addHaar_submodule volume _ hspan)

/-- **The induction step of Minkowski's theorem, as a decomposition.** Let `K, L` be polytopes in
`ℝᵐ⁺¹` that contain `0`, with `-cK ⊆ K` and `-cL ⊆ L` for some `c > 0`, and whose union spans
`ℝᵐ⁺¹`. For a direction `u`, let `j u` be a coordinate with `u (j u) ≠ 0` when `u ≠ 0`, so that
the projection `π_{j u}` that deletes it maps the face `F(K, u)` to a polytope of `ℝᵐ`. Let `W u`
be nonnegative coefficients of Minkowski's theorem for the projected faces `π_{j u} F(K, u)`,
`π_{j u} F(L, u)`.
Then there is a finite set `U` of nonzero directions, containing one direction for each pair of
faces `(F(K, v), F(L, v))` with `v ≠ 0`, such that for all `a, b > 0`,
`vol(aK + bL) = ∑_{u ∈ U} κ_u (a h_K(u) + b h_L(u)) ∑_i C(m, i) a^{m-i} b^i W_u(i)`: the sum of
the volumes of the pyramids over the faces of `aK + bL` ([CP22, proof of Lemma 6.7]), each the
product of the height `⟨u, ·⟩` of the pyramid and the volume of its base, projected. -/
theorem minkowski_succ_decomposition {m : ℕ} (j : (Fin (m + 1) → ℝ) → Fin (m + 1))
    (hj : ∀ u : Fin (m + 1) → ℝ, u ≠ 0 → u (j u) ≠ 0)
    {K L : Set (Fin (m + 1) → ℝ)} (hK : IsPolytope K) (hL : IsPolytope L)
    (hK0 : (0 : Fin (m + 1) → ℝ) ∈ K) (hL0 : (0 : Fin (m + 1) → ℝ) ∈ L) {c : ℝ} (hc : 0 < c)
    (hKc : ∀ x ∈ K, -(c • x) ∈ K) (hLc : ∀ x ∈ L, -(c • x) ∈ L)
    (hspan : Submodule.span ℝ (K ∪ L) = ⊤)
    (W : (Fin (m + 1) → ℝ) → ℕ → ℝ) (hW0 : ∀ u i, 0 ≤ W u i)
    (hW : ∀ u : Fin (m + 1) → ℝ, ∀ a b : ℝ, 0 < a → 0 < b →
      volume (a • (Fin.removeNth (j u) '' normalFace K u) +
        b • (Fin.removeNth (j u) '' normalFace L u)) = ENNReal.ofReal (binomForm m (W u) a b)) :
    ∃ U : Finset (Fin (m + 1) → ℝ), (∀ u ∈ U, u ≠ 0) ∧
      (∀ v : Fin (m + 1) → ℝ, v ≠ 0 → ∃ u ∈ U,
        normalFace K v = normalFace K u ∧ normalFace L v = normalFace L u) ∧
      ∀ a b : ℝ, 0 < a → 0 < b →
        volume (a • K + b • L) = ENNReal.ofReal (∑ u ∈ U,
          pyramidConst u (j u) *
            binomForm (m + 1) (binomLift m (support K u) (support L u) (W u)) a b) := by
  classical
  obtain ⟨hKne, hKcpt, hKcvx⟩ := hK.isConvexBody
  obtain ⟨hLne, hLcpt, hLcvx⟩ := hL.isConvexBody
  -- the directions `U`: one for each pair of faces `(F(K, v), F(L, v))`, `v ≠ 0`
  set pairF : (Fin (m + 1) → ℝ) → Set (Fin (m + 1) → ℝ) × Set (Fin (m + 1) → ℝ) :=
    fun v => (normalFace K v, normalFace L v) with hpairF
  have hT : (pairF '' {v | v ≠ 0}).Finite :=
    ((finite_range_normalFace hK).prod (finite_range_normalFace hL)).subset (by
      rintro _ ⟨v, -, rfl⟩
      exact ⟨⟨v, rfl⟩, ⟨v, rfl⟩⟩)
  set rep := Function.invFunOn pairF {v | v ≠ 0} with hrep
  have hrep_mem : ∀ φ ∈ pairF '' {v | v ≠ 0}, rep φ ≠ 0 ∧ pairF (rep φ) = φ := fun φ hφ =>
    ⟨Function.invFunOn_mem hφ, Function.invFunOn_eq hφ⟩
  set U : Finset (Fin (m + 1) → ℝ) := hT.toFinset.image rep with hU_def
  have hU : ∀ u ∈ U, u ≠ 0 ∧ ∃ φ ∈ pairF '' {v | v ≠ 0}, rep φ = u := by
    intro u hu
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hu
    have hφ' := hT.mem_toFinset.mp hφ
    exact ⟨(hrep_mem φ hφ').1, φ, hφ', rfl⟩
  -- points of the faces
  choose xK hxK using fun u => normalFace_nonempty hKcpt hKne u
  choose xL hxL using fun u => normalFace_nonempty hLcpt hLne u
  have hα : ∀ u, 0 ≤ support K u := fun u => support_nonneg_of_zero_mem hK0 u
  have hβ : ∀ u, 0 ≤ support L u := fun u => support_nonneg_of_zero_mem hL0 u
  have hκ : ∀ u ∈ U, 0 < pyramidConst u (j u) := fun u hu => pyramidConst_pos (hj u (hU u hu).1)
  refine ⟨U, fun u hu => (hU u hu).1, ?_, fun a b ha hb => ?_⟩
  · intro v hv
    have hφ : pairF v ∈ pairF '' {v | v ≠ 0} := ⟨v, hv, rfl⟩
    have h := (hrep_mem _ hφ).2
    simp only [hpairF, Prod.ext_iff] at h
    exact ⟨rep (pairF v), Finset.mem_image.mpr ⟨pairF v, hT.mem_toFinset.mpr hφ, rfl⟩,
      h.1.symm, h.2.symm⟩
  -- `P = aK + bL` has `0` as an interior point
  have hPpoly : IsPolytope (a • K + b • L) := hK.smul_add_smul hL a b
  obtain ⟨-, hPcpt, hPcvx⟩ := hPpoly.isConvexBody
  have hP0 : (0 : Fin (m + 1) → ℝ) ∈ a • K + b • L := by
    have h := add_mem_add (smul_mem_smul_set (a := a) hK0) (smul_mem_smul_set (a := b) hL0)
    simpa using h
  have hPc : ∀ z ∈ a • K + b • L, -(c • z) ∈ a • K + b • L := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have h := add_mem_add (smul_mem_smul_set (a := a) (hKc x hx))
      (smul_mem_smul_set (a := b) (hLc y hy))
    convert h using 1
    rw [smul_add, smul_neg, smul_neg, smul_comm c a, smul_comm c b, neg_add]
  have hPspan : Submodule.span ℝ (a • K + b • L) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro x (hx | hx)
    · have hmem : a • x ∈ a • K + b • L := by
        have h := add_mem_add (smul_mem_smul_set (a := a) hx) (smul_mem_smul_set (a := b) hL0)
        simpa using h
      have h := Submodule.smul_mem (Submodule.span ℝ (a • K + b • L)) a⁻¹
        (Submodule.subset_span hmem)
      rwa [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h
    · have hmem : b • x ∈ a • K + b • L := by
        have h := add_mem_add (smul_mem_smul_set (a := a) hK0) (smul_mem_smul_set (a := b) hx)
        simpa using h
      have h := Submodule.smul_mem (Submodule.span ℝ (a • K + b • L)) b⁻¹
        (Submodule.subset_span hmem)
      rwa [smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at h
  have hP0int : (0 : Fin (m + 1) → ℝ) ∈ interior (a • K + b • L) :=
    zero_mem_interior_of_neg_smul_mem hPcvx (interior_nonempty_of_span_eq_top hPcvx hP0 hPspan)
      hc hPc
  -- the faces of `P`
  have hFP : ∀ u, normalFace (a • K + b • L) u = a • normalFace K u + b • normalFace L u :=
    fun u => normalFace_smul_add_smul K L u ha hb
  have hcov : ∀ v : Fin (m + 1) → ℝ, v ≠ 0 →
      ∃ u ∈ U, normalFace (a • K + b • L) v = normalFace (a • K + b • L) u := by
    intro v hv
    have hφ : pairF v ∈ pairF '' {v | v ≠ 0} := ⟨v, hv, rfl⟩
    refine ⟨rep (pairF v), Finset.mem_image.mpr ⟨pairF v, hT.mem_toFinset.mpr hφ, rfl⟩, ?_⟩
    have h := (hrep_mem _ hφ).2
    simp only [hpairF, Prod.ext_iff] at h
    rw [hFP, hFP, h.1, h.2]
  have hinj : Set.InjOn (normalFace (a • K + b • L)) U := by
    intro u hu u' hu' huu
    obtain ⟨-, φ, hφ, rfl⟩ := hU u (Finset.mem_coe.mp hu)
    obtain ⟨-, φ', hφ', rfl⟩ := hU u' (Finset.mem_coe.mp hu')
    obtain ⟨h1, h2⟩ := normalFace_eq_of_normalFace_smul_add_smul_eq hKcpt hKne hLcpt hLne ha hb huu
    have hφφ : φ = φ' := by
      rw [← (hrep_mem φ hφ).2, ← (hrep_mem φ' hφ').2]
      exact Prod.ext h1 h2
    rw [hφφ]
  -- the volume of the pyramid over each face
  have hterm : ∀ u ∈ U, volume (pyramid (normalFace (a • K + b • L) u)) =
      ENNReal.ofReal (pyramidConst u (j u) *
        binomForm (m + 1) (binomLift m (support K u) (support L u) (W u)) a b) := by
    intro u hu
    have hu0 := (hU u hu).1
    have hxK' : u ⬝ᵥ xK u = support K u := support_eq_of_mem_normalFace (hxK u)
    have hxL' : u ⬝ᵥ xL u = support L u := support_eq_of_mem_normalFace (hxL u)
    have hval : ∀ z ∈ normalFace (a • K + b • L) u,
        u ⬝ᵥ z = a * support K u + b * support L u := by
      intro z hz
      rw [hFP] at hz
      obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := hz
      have hx' : u ⬝ᵥ x = support K u := support_eq_of_mem_normalFace hx
      have hy' : u ⬝ᵥ y = support L u := support_eq_of_mem_normalFace hy
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hx', hy']
    have hmemP : a • xK u + b • xL u ∈ normalFace (a • K + b • L) u := by
      rw [hFP]
      exact add_mem_add (smul_mem_smul_set (hxK u)) (smul_mem_smul_set (hxL u))
    have hcpos : 0 < a * support K u + b * support L u := by
      rw [← hval _ hmemP]
      exact dotProduct_pos_of_mem_normalFace hP0int hu0 hmemP
    have hproj : Fin.removeNth (j u) '' normalFace (a • K + b • L) u =
        a • (Fin.removeNth (j u) '' normalFace K u) +
          b • (Fin.removeNth (j u) '' normalFace L u) := by
      rw [hFP]
      exact image_smul_add_smul (LinearMap.funLeft ℝ ℝ (j u).succAbove) a b _ _
    rw [volume_pyramid (hj u hu0) (isCompact_normalFace hPcpt u) hcpos hval, hproj,
      hW u a b ha hb, ← ENNReal.ofReal_mul (mul_nonneg (hκ u hu).le hcpos.le), mul_assoc,
      mul_binomForm]
  rw [volume_eq_sum_volume_pyramid hPcpt hPcvx hP0int U (fun u hu => (hU u hu).1) hcov hinj,
    Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun u hu => mul_nonneg
      (hκ u hu).le (binomForm_nonneg (binomLift_nonneg (hα u) (hβ u) (hW0 u)) ha.le hb.le))]

/-- **The induction step of Minkowski's theorem**, for centered polytopes: if Minkowski's theorem
holds in `ℝᵐ`, it holds in `ℝᵐ⁺¹` for polytopes `K, L ∋ 0` with `-c K ⊆ K` and `-c L ⊆ L` for
some `c > 0`. See the module docstring. -/
theorem minkowski_succ_of_centered {m : ℕ}
    (ih : ∀ K L : Set (Fin m → ℝ), IsPolytope K → IsPolytope L → ∃ V : ℕ → ℝ,
      (∀ i, 0 ≤ V i) ∧ ∀ a b : ℝ, 0 < a → 0 < b →
        volume (a • K + b • L) = ENNReal.ofReal (binomForm m V a b))
    {K L : Set (Fin (m + 1) → ℝ)} (hK : IsPolytope K) (hL : IsPolytope L)
    (hK0 : (0 : Fin (m + 1) → ℝ) ∈ K) (hL0 : (0 : Fin (m + 1) → ℝ) ∈ L) {c : ℝ} (hc : 0 < c)
    (hKc : ∀ x ∈ K, -(c • x) ∈ K) (hLc : ∀ x ∈ L, -(c • x) ∈ L) :
    ∃ V : ℕ → ℝ, (∀ i, 0 ≤ V i) ∧ ∀ a b : ℝ, 0 < a → 0 < b →
      volume (a • K + b • L) = ENNReal.ofReal (binomForm (m + 1) V a b) := by
  classical
  by_cases hspan : Submodule.span ℝ (K ∪ L) = ⊤
  swap
  · refine ⟨0, fun _ => le_rfl, fun a b _ _ => ?_⟩
    rw [volume_smul_add_smul_eq_zero_of_span_ne_top hspan a b, binomForm_zero,
      ENNReal.ofReal_zero]
  -- a coordinate `j u` with `u (j u) ≠ 0`, and the induction hypothesis for the projected faces
  have hjex : ∀ u : Fin (m + 1) → ℝ, u ≠ 0 → ∃ j, u j ≠ 0 := fun u hu => Function.ne_iff.mp hu
  choose! j hj using hjex
  have hπ : ∀ (u : Fin (m + 1) → ℝ) (M : Set (Fin (m + 1) → ℝ)), IsPolytope M →
      IsPolytope (Fin.removeNth (j u) '' normalFace M u) := fun u M hM =>
    (isPolytope_normalFace hM u).image (LinearMap.funLeft ℝ ℝ (j u).succAbove)
  choose W hW0 hW using fun u => ih _ _ (hπ u K hK) (hπ u L hL)
  obtain ⟨U, hU0, -, hvol⟩ :=
    minkowski_succ_decomposition j hj hK hL hK0 hL0 hc hKc hLc hspan W hW0 hW
  refine ⟨fun i => ∑ u ∈ U,
      pyramidConst u (j u) * binomLift m (support K u) (support L u) (W u) i,
    fun i => Finset.sum_nonneg fun u hu => mul_nonneg (pyramidConst_pos (hj u (hU0 u hu))).le
      (binomLift_nonneg (support_nonneg_of_zero_mem hK0 u) (support_nonneg_of_zero_mem hL0 u)
        (hW0 u) i), fun a b ha hb => ?_⟩
  rw [hvol a b ha hb]
  congr 1
  rw [binomForm_sum]
  exact Finset.sum_congr rfl fun u hu => (binomForm_const_mul _ _ _ _ _).symm

/-- **Minkowski's theorem for two polytopes** ([CP22, Thm 6.1] with `r = 2`, for polytopes):
for polytopes `K, L ⊂ ℝⁿ` there are reals `V_i ≥ 0` (the mixed volumes `V(K[n - i], L[i])`) with
`vol(aK + bL) = ∑_{i=0}^{n} C(n, i) a^{n-i} b^i V_i` for all `a, b > 0`. By induction on `n`;
see the module docstring. -/
theorem minkowski_volume_smul_add_smul (n : ℕ) (K L : Set (Fin n → ℝ)) (hK : IsPolytope K)
    (hL : IsPolytope L) :
    ∃ V : ℕ → ℝ, (∀ i, 0 ≤ V i) ∧ ∀ a b : ℝ, 0 < a → 0 < b →
      volume (a • K + b • L) =
        ENNReal.ofReal
          (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a ^ (n - i) * b ^ i * V i) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun _ => zero_le_one, fun a b _ _ => ?_⟩
    obtain ⟨x, hx⟩ := (hK.smul_add_smul hL a b).isConvexBody.1
    have huniv : a • K + b • L = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    rw [huniv]
    simp [volume_pi]
  | succ m ih =>
    obtain ⟨p, hp, cK, hcK, hpK⟩ := hK.exists_smul_sub_smul_mem
    obtain ⟨q, hq, cL, hcL, hqL⟩ := hL.exists_smul_sub_smul_mem
    have hK' := hK.add_singleton (-p)
    have hL' := hL.add_singleton (-q)
    have hK'0 : (0 : Fin (m + 1) → ℝ) ∈ K + {-p} := ⟨p, hp, -p, rfl, add_neg_cancel p⟩
    have hL'0 : (0 : Fin (m + 1) → ℝ) ∈ L + {-q} := ⟨q, hq, -q, rfl, add_neg_cancel q⟩
    -- `-cK (K - p) ⊆ K - p` and `-cL (L - q) ⊆ L - q`
    have hrefl : ∀ (M : Set (Fin (m + 1) → ℝ)) (r : Fin (m + 1) → ℝ) (cM : ℝ),
        (∀ x ∈ M, (1 + cM) • r - cM • x ∈ M) → ∀ x ∈ M + {-r}, -(cM • x) ∈ M + {-r} := by
      rintro M r cM hM _ ⟨x, hx, _, rfl, rfl⟩
      refine ⟨(1 + cM) • r - cM • x, hM x hx, -r, rfl, ?_⟩
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    set c := min cK cL with hc_def
    have hc : 0 < c := lt_min hcK hcL
    have hK'c : ∀ x ∈ K + {-p}, -(c • x) ∈ K + {-p} := fun x hx =>
      neg_smul_mem_of_le hK'.isConvexBody.2.2 hK'0 hcK hc.le (min_le_left _ _)
        (hrefl K p cK hpK) hx
    have hL'c : ∀ x ∈ L + {-q}, -(c • x) ∈ L + {-q} := fun x hx =>
      neg_smul_mem_of_le hL'.isConvexBody.2.2 hL'0 hcL hc.le (min_le_right _ _)
        (hrefl L q cL hqL) hx
    obtain ⟨V, hV0, hV⟩ := minkowski_succ_of_centered ih hK' hL' hK'0 hL'0 hc hK'c hL'c
    refine ⟨V, hV0, fun a b ha hb => ?_⟩
    have h := hV a b ha hb
    rw [smul_add_singleton_add_smul_add_singleton, volume_add_singleton] at h
    exact h

/-! ### Mixed volumes -/

open Classical in
/-- **The mixed volumes of two polytopes** `K, L ⊂ ℝⁿ`: for `i ≤ n`, `mixedVolume K L i` is the
mixed volume `V(K[n - i], L[i])`, the coefficient `V_i` of Minkowski's theorem
(`minkowski_volume_smul_add_smul`), which the volumes determine (`mixedVolume_unique`). It is `0`
for `i > n`, and when `K` or `L` is not a polytope. -/
noncomputable def mixedVolume {n : ℕ} (K L : Set (Fin n → ℝ)) (i : ℕ) : ℝ :=
  if h : IsPolytope K ∧ IsPolytope L ∧ i ≤ n then
    (minkowski_volume_smul_add_smul n K L h.1 h.2.1).choose i
  else 0

theorem mixedVolume_nonneg {n : ℕ} (K L : Set (Fin n → ℝ)) (i : ℕ) : 0 ≤ mixedVolume K L i := by
  unfold mixedVolume
  split_ifs with h
  · exact (minkowski_volume_smul_add_smul n K L h.1 h.2.1).choose_spec.1 i
  · exact le_rfl

/-- **Minkowski's theorem for two polytopes, with the mixed volumes**: for polytopes
`K, L ⊂ ℝⁿ` and `a, b > 0`, `vol(aK + bL) = ∑_{i=0}^{n} C(n, i) a^{n-i} b^i V(K[n - i], L[i])`. -/
theorem volume_smul_add_smul_eq_mixedVolume {n : ℕ} {K L : Set (Fin n → ℝ)} (hK : IsPolytope K)
    (hL : IsPolytope L) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume (a • K + b • L) =
      ENNReal.ofReal (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * a ^ (n - i) * b ^ i * mixedVolume K L i) := by
  rw [(minkowski_volume_smul_add_smul n K L hK hL).choose_spec.2 a b ha hb]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp [mixedVolume, hK, hL, hin]

/-- **The volumes determine the mixed volumes**: if `V ≥ 0` and
`vol(aK + bL) = ∑_{i=0}^{n} C(n, i) a^{n-i} b^i V_i` for all `a, b > 0`, then
`V_i = V(K[n - i], L[i])` for `i ≤ n` (`bernstein_coeff_eq`). -/
theorem mixedVolume_unique {n : ℕ} {K L : Set (Fin n → ℝ)} (hK : IsPolytope K)
    (hL : IsPolytope L) (V : ℕ → ℝ) (hV0 : ∀ i, 0 ≤ V i)
    (hV : ∀ a b : ℝ, 0 < a → 0 < b →
      volume (a • K + b • L) =
        ENNReal.ofReal
          (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a ^ (n - i) * b ^ i * V i)) :
    ∀ i ≤ n, V i = mixedVolume K L i := by
  apply bernstein_coeff_eq
  intro c hc
  have hc1 : 0 < 1 - c := by linarith [hc.2]
  have h := hV (1 - c) c hc1 hc.1
  rw [volume_smul_add_smul_eq_mixedVolume hK hL hc1 hc.1] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (binomForm_nonneg hV0 hc1.le hc.1.le)
    (binomForm_nonneg (mixedVolume_nonneg K L) hc1.le hc.1.le)).mp h.symm

/-- **The volumes determine the mixed volumes**, for `int K ≠ ∅` and any real `V`: if
`vol(aK + bL) = ∑_{i=0}^{n} C(n, i) a^{n-i} b^i V_i` for all `a, b > 0`, then
`V_i = V(K[n - i], L[i])` for `i ≤ n`. The volumes are positive (`volume_smul_add_smul_pos`). -/
theorem mixedVolume_unique_of_interior {n : ℕ} {K L : Set (Fin n → ℝ)} (hK : IsPolytope K)
    (hL : IsPolytope L) (hKi : (interior K).Nonempty) (V : ℕ → ℝ)
    (hV : ∀ a b : ℝ, 0 < a → 0 < b →
      volume (a • K + b • L) =
        ENNReal.ofReal
          (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a ^ (n - i) * b ^ i * V i)) :
    ∀ i ≤ n, V i = mixedVolume K L i := by
  apply bernstein_coeff_eq
  intro c hc
  have hc1 : 0 < 1 - c := by linarith [hc.2]
  have hpos := volume_smul_add_smul_pos hKi hL.isConvexBody.1 hc1 c
  have h := hV (1 - c) c hc1 hc.1
  rw [h] at hpos
  rw [volume_smul_add_smul_eq_mixedVolume hK hL hc1 hc.1] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (ENNReal.ofReal_pos.mp hpos).le
    (binomForm_nonneg (mixedVolume_nonneg K L) hc1.le hc.1.le)).mp h.symm

/-- **Translation invariance of mixed volumes** ([CP22, §6.1]): translating the two polytopes
does not change `V(K[n - i], L[i])`. The translated volume expansion differs from the original one
by a translation, so `mixedVolume_unique` identifies its coefficients. -/
theorem mixedVolume_add_singleton {n : ℕ} {K L : Set (Fin n → ℝ)}
    (hK : IsPolytope K) (hL : IsPolytope L) (p q : Fin n → ℝ) :
    ∀ i ≤ n, mixedVolume (K + {p}) (L + {q}) i = mixedVolume K L i := by
  intro i hi
  symm
  apply mixedVolume_unique (hK.add_singleton p) (hL.add_singleton q) (mixedVolume K L)
    (mixedVolume_nonneg K L)
  intro a b ha hb
  rw [smul_add_singleton_add_smul_add_singleton, volume_add_singleton,
    volume_smul_add_smul_eq_mixedVolume hK hL ha hb]
  exact hi

/-- **Symmetry of mixed volumes** ([CP22, §6.1]): exchanging `K` and `L` reflects the index,
`V(K[n - i], L[i]) = V(L[i], K[n - i])`. The reflected coefficients are nonnegative and satisfy
the volume expansion for `L, K`, so `mixedVolume_unique` identifies them. -/
theorem mixedVolume_symm {n : ℕ} {K L : Set (Fin n → ℝ)} (hK : IsPolytope K)
    (hL : IsPolytope L) : ∀ i ≤ n, mixedVolume K L i = mixedVolume L K (n - i) := by
  intro i hi
  have h := mixedVolume_unique hL hK (fun j => mixedVolume K L (n - j))
    (fun j => mixedVolume_nonneg K L (n - j)) (fun a b ha hb => ?_)
    (n - i) (Nat.sub_le n i)
  · rwa [Nat.sub_sub_self hi] at h
  · rw [add_comm, volume_smul_add_smul_eq_mixedVolume hK hL hb ha]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show n + 1 - 1 - j = n - j by omega, Nat.choose_symm hj', Nat.sub_sub_self hj']
    ring

/-- **`V(K, …, K) = Vol_n(K)`** ([CP22, §6.1]): for a polytope `K ⊂ ℝⁿ` and `i ≤ n`,
`V(K[n - i], K[i]) = vol(K)`, as `vol(aK + bK) = (a + b)ⁿ vol(K)`. -/
theorem mixedVolume_self {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsPolytope K) :
    ∀ i ≤ n, mixedVolume K K i = (volume K).toReal := by
  intro i hi
  refine (mixedVolume_unique hK hK (fun _ => (volume K).toReal) (fun _ => ENNReal.toReal_nonneg)
    (fun a b ha hb => ?_) i hi).symm
  have hfin : volume K ≠ ⊤ := hK.isConvexBody.2.1.measure_lt_top.ne
  calc volume (a • K + b • K) = ENNReal.ofReal ((a + b) ^ n) * volume K := by
        rw [← hK.isConvexBody.2.2.add_smul ha.le hb.le, Measure.addHaar_smul,
          Module.finrank_fin_fun, abs_of_nonneg (by positivity)]
    _ = ENNReal.ofReal ((a + b) ^ n) * ENNReal.ofReal (volume K).toReal := by
        rw [ENNReal.ofReal_toReal hfin]
    _ = ENNReal.ofReal ((a + b) ^ n * (volume K).toReal) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = _ := by
        congr 1
        rw [add_comm a b, add_pow, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The Alexandrov–Fenchel inequality for mixed volumes -/

/-- **The Alexandrov–Fenchel inequality for the mixed volumes of two strongly isomorphic polytopes
with nonempty interior, for the indices `2 ≤ i ≤ n - 2`** ([CP22, Thm 6.2] with `A = K`, `B = L`
and `(K₁, …, K_{n−2}) = (K[n - i - 1], L[i - 1])`):
`V(K[n - i + 1], L[i - 1]) · V(K[n - i - 1], L[i + 1]) ≤ V(K[n - i], L[i])²`. It is
`AlexandrovFenchelStronglyIsomorphicInner` with the mixed volumes in place of the reals `V_i`
(`alexandrovFenchelStronglyIsomorphicInner_iff`). Not in Mathlib; a hypothesis here. -/
def AlexandrovFenchelMixedVolumeInner : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ K L : Set (Fin n → ℝ),
    IsPolytope K → IsPolytope L → (interior K).Nonempty → (interior L).Nonempty →
    StronglyIsomorphic K L → ∀ i, 2 ≤ i → i + 2 ≤ n →
    mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2

/-- **`AlexandrovFenchelStronglyIsomorphicInner` is the Alexandrov–Fenchel inequality for mixed
volumes** (`AlexandrovFenchelMixedVolumeInner`): by Minkowski's theorem the mixed volumes satisfy
its hypothesis on `V` (`volume_smul_add_smul_eq_mixedVolume`), and every `V` that does is the
sequence of mixed volumes (`mixedVolume_unique_of_interior`). -/
theorem alexandrovFenchelStronglyIsomorphicInner_iff :
    AlexandrovFenchelStronglyIsomorphicInner ↔ AlexandrovFenchelMixedVolumeInner := by
  constructor
  · intro h n hn K L hK hL hKi hLi hKL i hi hin
    exact h n hn K L hK hL hKi hLi hKL (mixedVolume K L)
      (fun a b ha hb => volume_smul_add_smul_eq_mixedVolume hK hL ha hb) i hi hin
  · intro h n hn K L hK hL hKi hLi hKL V hV i hi hin
    have heq := mixedVolume_unique_of_interior hK hL hKi V hV
    rw [heq (i - 1) (by omega), heq (i + 1) (by omega), heq i (by omega)]
    exact h n hn K L hK hL hKi hLi hKL i hi hin

/-- **The lower half of `AlexandrovFenchelMixedVolumeInner`**: the same inequalities only for
`2 ≤ i` and `2i ≤ n`. The upper indices follow by exchanging `K` and `L` and reflecting `i`
(`alexandrovFenchelMixedVolumeInner_of_lower`). Not in Mathlib; a hypothesis here. -/
def AlexandrovFenchelMixedVolumeInnerLower : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ K L : Set (Fin n → ℝ),
    IsPolytope K → IsPolytope L → (interior K).Nonempty → (interior L).Nonempty →
    StronglyIsomorphic K L → ∀ i, 2 ≤ i → 2 * i ≤ n →
    mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2

/-- The lower-half inequalities give all the inner-index inequalities. If `2i > n`, apply the
lower-half hypothesis to `L, K` at `n - i` and use `mixedVolume_symm` at `i - 1, i, i + 1`. -/
theorem alexandrovFenchelMixedVolumeInner_of_lower
    (h : AlexandrovFenchelMixedVolumeInnerLower) : AlexandrovFenchelMixedVolumeInner := by
  intro n hn K L hK hL hKi hLi hKL i hi hin
  by_cases hil : 2 * i ≤ n
  · exact h n hn K L hK hL hKi hLi hKL i hi hil
  · have h' := h n hn L K hL hK hLi hKi (fun u hu => (hKL u hu).symm)
      (n - i) (by omega) (by omega)
    rw [show n - i - 1 = n - (i + 1) by omega,
      show n - i + 1 = n - (i - 1) by omega] at h'
    rw [← mixedVolume_symm hK hL (i + 1) (by omega),
      ← mixedVolume_symm hK hL (i - 1) (by omega),
      ← mixedVolume_symm hK hL i (by omega)] at h'
    simpa [mul_comm] using h'

/-- `AlexandrovFenchelMixedVolumeInner` contains its lower-half restriction. -/
theorem AlexandrovFenchelMixedVolumeInner.lower (h : AlexandrovFenchelMixedVolumeInner) :
    AlexandrovFenchelMixedVolumeInnerLower :=
  fun n hn K L hK hL hKi hLi hKL i hi hin =>
    h n hn K L hK hL hKi hLi hKL i hi (by omega)

/-- The inner-index Alexandrov–Fenchel inequality is equivalent to its lower half. -/
theorem alexandrovFenchelMixedVolumeInner_iff_lower :
    AlexandrovFenchelMixedVolumeInner ↔ AlexandrovFenchelMixedVolumeInnerLower :=
  ⟨AlexandrovFenchelMixedVolumeInner.lower, alexandrovFenchelMixedVolumeInner_of_lower⟩

/-- **The centered lower half of `AlexandrovFenchelMixedVolumeInner`**: the lower-half
inequalities only for strongly isomorphic polytopes with `0` in their interiors. Translation
invariance makes this equivalent to `AlexandrovFenchelMixedVolumeInnerLower`
(`alexandrovFenchelMixedVolumeInnerLower_iff_centered`). Not in Mathlib; a hypothesis here. -/
def AlexandrovFenchelMixedVolumeInnerLowerCentered : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ K L : Set (Fin n → ℝ),
    IsPolytope K → IsPolytope L → (0 : Fin n → ℝ) ∈ interior K →
    (0 : Fin n → ℝ) ∈ interior L → StronglyIsomorphic K L → ∀ i, 2 ≤ i → 2 * i ≤ n →
    mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2

/-- The lower-half inequalities contain their restriction to polytopes centered at the origin. -/
theorem AlexandrovFenchelMixedVolumeInnerLower.centered
    (h : AlexandrovFenchelMixedVolumeInnerLower) :
    AlexandrovFenchelMixedVolumeInnerLowerCentered :=
  fun n hn K L hK hL hK0 hL0 hKL i hi hin =>
    h n hn K L hK hL ⟨0, hK0⟩ ⟨0, hL0⟩ hKL i hi hin

/-- The centered lower-half inequalities give the lower half for all nonempty interiors. Choose
interior points `p ∈ K` and `q ∈ L`, apply the centered hypothesis to `K - p` and `L - q`, and
rewrite the mixed volumes by translation invariance. -/
theorem alexandrovFenchelMixedVolumeInnerLower_of_centered
    (h : AlexandrovFenchelMixedVolumeInnerLowerCentered) :
    AlexandrovFenchelMixedVolumeInnerLower := by
  intro n hn K L hK hL hKi hLi hKL i hi hin
  obtain ⟨p, hp⟩ := hKi
  obtain ⟨q, hq⟩ := hLi
  have h' := h n hn (K + {-p}) (L + {-q}) (hK.add_singleton (-p)) (hL.add_singleton (-q))
    (zero_mem_interior_add_singleton hp) (zero_mem_interior_add_singleton hq)
    (hKL.add_singleton (-p) (-q)) i hi hin
  rw [mixedVolume_add_singleton hK hL (-p) (-q) (i - 1) (by omega),
    mixedVolume_add_singleton hK hL (-p) (-q) (i + 1) (by omega),
    mixedVolume_add_singleton hK hL (-p) (-q) i (by omega)] at h'
  exact h'

/-- The lower-half Alexandrov–Fenchel inequality is equivalent to its centered restriction. -/
theorem alexandrovFenchelMixedVolumeInnerLower_iff_centered :
    AlexandrovFenchelMixedVolumeInnerLower ↔ AlexandrovFenchelMixedVolumeInnerLowerCentered :=
  ⟨AlexandrovFenchelMixedVolumeInnerLower.centered,
    alexandrovFenchelMixedVolumeInnerLower_of_centered⟩

/-! ### Scaling, and the normalization to volume one -/

/-- Scaling a polytope gives a polytope. -/
theorem IsPolytope.smul {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} (hK : IsPolytope K) (r : ℝ) :
    IsPolytope (r • K) := by
  have h0 : IsPolytope ({0} : Set (ι → ℝ)) :=
    ⟨{0}, finite_singleton 0, singleton_nonempty 0, (convexHull_singleton 0).symm⟩
  simpa using hK.smul_add_smul h0 r 1

/-- Scaling by `r ≠ 0` keeps the origin in the interior. -/
theorem zero_mem_interior_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : (0 : E) ∈ interior K) {r : ℝ} (hr : r ≠ 0) : (0 : E) ∈ interior (r • K) := by
  rw [interior_smul₀ hr]
  simpa using (smul_mem_smul_set (a := r) hK)

/-- Scaling preserves strong isomorphism: `F(rK, u) = r F(K, u)`, and scaling does not change
the `vectorSpan` of a nonempty set. -/
theorem StronglyIsomorphic.smul {ι : Type*} [Fintype ι] {K L : Set (ι → ℝ)}
    (hKL : StronglyIsomorphic K L) (hK : IsPolytope K) (hL : IsPolytope L) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) : StronglyIsomorphic (r • K) (s • L) := by
  intro u hu
  have hface : ∀ (M : Set (ι → ℝ)) (a : ℝ), 0 < a →
      normalFace (a • M) u = a • normalFace M u := by
    intro M a ha
    have h0 : normalFace ({0} : Set (ι → ℝ)) u = {0} := by
      ext z
      simp [normalFace]
      intro hz
      subst z
      simp
    simpa [h0] using normalFace_smul_add_smul M {0} u ha one_pos
  have hspan : ∀ (F : Set (ι → ℝ)), F.Nonempty → ∀ (a : ℝ), a ≠ 0 →
      vectorSpan ℝ (a • F) = vectorSpan ℝ F := by
    intro F hF a ha
    have h := vectorSpan_smul_add_smul hF (singleton_nonempty (0 : ι → ℝ)) ha one_ne_zero
    simpa using h
  rw [hface K r hr, hface L s hs,
    hspan _ (normalFace_nonempty hK.isConvexBody.2.1 hK.isConvexBody.1 u) r hr.ne',
    hspan _ (normalFace_nonempty hL.isConvexBody.2.1 hL.isConvexBody.1 u) s hs.ne']
  exact hKL u hu

/-- **Homogeneity of mixed volumes** ([CP22, §6.1], the multilinearity "V(λK + λ′K′, K₂, …, Kₙ) =
λ V(K, K₂, …, Kₙ) + λ′ V(K′, K₂, …, Kₙ)", in each argument): `V(rK[n - i], sL[i]) = r^{n-i} s^i V(K[n - i], L[i])`.
The volume expansion of the scaled pair is that of the pair rescaled by `(ar, bs)`. -/
theorem mixedVolume_smul {n : ℕ} {K L : Set (Fin n → ℝ)}
    (hK : IsPolytope K) (hL : IsPolytope L) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∀ i ≤ n, mixedVolume (r • K) (s • L) i = r ^ (n - i) * s ^ i * mixedVolume K L i := by
  intro i hi
  symm
  apply mixedVolume_unique (hK.smul r) (hL.smul s)
    (fun j => r ^ (n - j) * s ^ j * mixedVolume K L j)
    (fun j => mul_nonneg (by positivity) (mixedVolume_nonneg K L j))
  intro a b ha hb
  rw [smul_smul, smul_smul, mul_comm a r, mul_comm b s,
    volume_smul_add_smul_eq_mixedVolume hK hL (mul_pos hr ha) (mul_pos hs hb)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
  exact hi

/-- **Normalization to volume one.** Every polytope in `ℝⁿ`, `n ≥ 1`, with `0` in its interior has
a positive multiple of volume one with `0` still in its interior. -/
theorem exists_unitVolume_smul {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℝ)}
    (hK : IsPolytope K) (hK0 : (0 : Fin n → ℝ) ∈ interior K) :
    ∃ r : ℝ, 0 < r ∧ volume (r • K) = 1 ∧ (0 : Fin n → ℝ) ∈ interior (r • K) := by
  have hKpos : 0 < volume K := Measure.measure_pos_of_nonempty_interior volume ⟨0, hK0⟩
  have hKt : volume K ≠ ⊤ := hK.isConvexBody.2.1.measure_lt_top.ne
  have hKv : 0 < (volume K).toReal := ENNReal.toReal_pos hKpos.ne' hKt
  set α := (volume K).toReal ^ (n : ℝ)⁻¹ with hα_def
  have hα : 0 < α := Real.rpow_pos_of_pos hKv _
  have hαn : α ^ n = (volume K).toReal := Real.rpow_inv_natCast_pow hKv.le (by omega : n ≠ 0)
  refine ⟨α⁻¹, inv_pos.mpr hα, ?_, zero_mem_interior_smul hK0 (inv_ne_zero hα.ne')⟩
  rw [volume_smul_fin, abs_of_pos (inv_pos.mpr hα), ← ENNReal.ofReal_toReal hKt,
    ← hαn, ← ENNReal.ofReal_mul (by positivity), inv_pow,
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- **The centered lower half of the inner-index Alexandrov–Fenchel inequality, for polytopes of
volume one**: the centered hypothesis only for strongly isomorphic polytopes with `0` in their
interiors and volume one. By homogeneity it is equivalent to
`AlexandrovFenchelMixedVolumeInnerLowerCentered`
(`alexandrovFenchelMixedVolumeInnerLowerCentered_iff_unitVolume`). Not in Mathlib; a hypothesis
here. -/
def AlexandrovFenchelMixedVolumeInnerLowerUnitVolume : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ K L : Set (Fin n → ℝ),
    IsPolytope K → IsPolytope L → (0 : Fin n → ℝ) ∈ interior K →
    (0 : Fin n → ℝ) ∈ interior L → volume K = 1 → volume L = 1 →
    StronglyIsomorphic K L → ∀ i, 2 ≤ i → 2 * i ≤ n →
    mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2

/-- The centered lower-half inequalities contain their restriction to polytopes of volume one. -/
theorem AlexandrovFenchelMixedVolumeInnerLowerCentered.unitVolume
    (h : AlexandrovFenchelMixedVolumeInnerLowerCentered) :
    AlexandrovFenchelMixedVolumeInnerLowerUnitVolume :=
  fun n hn K L hK hL hK0 hL0 _ _ hKL i hi hin =>
    h n hn K L hK hL hK0 hL0 hKL i hi hin

/-- The lower-half inequalities for polytopes of volume one give the centered lower half: scale
each polytope to volume one and use homogeneity. The two powers of `r` and of `s` on the left
multiply to the square of the power on the right. -/
theorem alexandrovFenchelMixedVolumeInnerLowerCentered_of_unitVolume
    (h : AlexandrovFenchelMixedVolumeInnerLowerUnitVolume) :
    AlexandrovFenchelMixedVolumeInnerLowerCentered := by
  intro n hn K L hK hL hK0 hL0 hKL i hi hin
  obtain ⟨r, hr, hKr, hK0'⟩ := exists_unitVolume_smul hn hK hK0
  obtain ⟨s, hs, hLs, hL0'⟩ := exists_unitVolume_smul hn hL hL0
  have h' := h n hn (r • K) (s • L) (hK.smul r) (hL.smul s) hK0' hL0' hKr hLs
    (hKL.smul hK hL hr hs) i hi hin
  rw [mixedVolume_smul hK hL hr hs (i - 1) (by omega),
    mixedVolume_smul hK hL hr hs (i + 1) (by omega),
    mixedVolume_smul hK hL hr hs i (by omega),
    show n - (i - 1) = n - i + 1 by omega, show n - (i + 1) = n - i - 1 by omega] at h'
  set C := r ^ (n - i + 1) * s ^ (i - 1) * r ^ (n - i - 1) * s ^ (i + 1) with hCdef
  have hCeq : C = (r ^ (n - i) * s ^ i) ^ 2 := by
    have h1 : (n - i + 1) + (n - i - 1) = 2 * (n - i) := by omega
    have h2 : (i - 1) + (i + 1) = 2 * i := by omega
    calc C = r ^ ((n - i + 1) + (n - i - 1)) * s ^ ((i - 1) + (i + 1)) := by
          dsimp [C]; rw [pow_add, pow_add]; ring
    _ = r ^ (2 * (n - i)) * s ^ (2 * i) := by rw [h1, h2]
    _ = (r ^ (n - i) * s ^ i) ^ 2 := by rw [pow_mul, pow_mul]; ring
  have hC : 0 < C := by dsimp [C]; positivity
  have hright : (r ^ (n - i) * s ^ i * mixedVolume K L i) ^ 2 = C * mixedVolume K L i ^ 2 := by
    calc
      (r ^ (n - i) * s ^ i * mixedVolume K L i) ^ 2 =
          (r ^ (n - i) * s ^ i) ^ 2 * mixedVolume K L i ^ 2 := by ring
      _ = C * mixedVolume K L i ^ 2 := by rw [hCeq]
  have hleft : (r ^ (n - i + 1) * s ^ (i - 1) * mixedVolume K L (i - 1)) *
      (r ^ (n - i - 1) * s ^ (i + 1) * mixedVolume K L (i + 1)) =
      C * (mixedVolume K L (i - 1) * mixedVolume K L (i + 1)) := by
    dsimp [C]; ring
  rw [hleft, hright] at h'
  exact le_of_mul_le_mul_left h' hC

/-- The centered lower-half Alexandrov–Fenchel inequality is equivalent to its restriction to
polytopes of volume one. -/
theorem alexandrovFenchelMixedVolumeInnerLowerCentered_iff_unitVolume :
    AlexandrovFenchelMixedVolumeInnerLowerCentered ↔
      AlexandrovFenchelMixedVolumeInnerLowerUnitVolume :=
  ⟨AlexandrovFenchelMixedVolumeInnerLowerCentered.unitVolume,
    alexandrovFenchelMixedVolumeInnerLowerCentered_of_unitVolume⟩

end PosetSharedMiddle
