import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Hyperbolic matrices, and the local–global principle for them

The proof of the Alexandrov–Fenchel inequality in [CP22, §6] is an induction on the dimension
whose algebraic engine is the local–global principle for combinatorial atlases, [CP22, Thm 3.4].
This module proves that engine for a vertex whose out-neighbors are sinks, which is the shape of
the atlas of [CP22, §6.4], together with the lemma on hyperbolic quadratic forms it rests on
([CP22, Lem 3.5], [SvH19, Lem 2.9]) and the two facts that [CP22] takes from the Perron–Frobenius
theorem. The mixed volume matrices of [CP22, §6.3] are not formalized, so nothing here is applied
to mixed volumes yet (`VERIFY-318.md`, Part XIII).

## Statements

A real square matrix `M` is *hyperbolic* ([CP22, (Hyp)]) if for all vectors `v`, `w` with
`⟨w, Mw⟩ > 0`, `⟨v, Mw⟩² ≥ ⟨v, Mv⟩ ⟨w, Mw⟩`, where `bform M v w = v ⬝ᵥ (M *ᵥ w)` is `⟨v, w⟩_M`.

* `isHyperbolic_iff_complement`: for a symmetric `M`, `M` is hyperbolic if and only if there is
  a vector `g` such that `⟨v, Mg⟩ = 0` implies `⟨v, Mv⟩ ≤ 0` for all `v` ([CP22, (NDC)], [SvH19,
  Lem 2.9(2)]); `isHyperbolic_of_complement` is the direction used below.
* `isHyperbolic_iff_eigenvectors_parallel`: for a symmetric `M`, `M` is hyperbolic if and only if
  any two nonzero eigenvectors of `M` with positive eigenvalues are parallel ([SvH19, Lem 2.9(3)]:
  the positive eigenspace has dimension at most one).
* `nonpos_of_orthogonal`: the claim in the proof of [CP22, Thm 3.4], for a symmetric matrix in
  the standard inner product (see the proof below).
* `isHyperbolic_of_localGlobal`, the induction step. Let `M` be symmetric, `h > 0`, `Mh > 0`,
  and let `N := normalized M h = diag(h_i / (Mh)_i) · M`, so that `Nh = h`. Suppose
    - every nonzero eigenvector of `N` has eigenvalue at most `1`, and every eigenvector of `N`
      for the eigenvalue `1` is a multiple of `h` (the Perron–Frobenius facts);
    - `⟨v, Mv⟩ ≤ ∑_i (h_i / (Mh)_i) (Mv)_i²` for all `v` (the inequality (3.3) of [CP22]).
  Then `M` is hyperbolic.
* `bochner_of_inh_pull`: the inequality (3.3) follows from the inheritance and pullback
  properties, `(Mv)_i = ⟨v, B_i h⟩_{B_i}` and `⟨v, Mv⟩ ≤ ∑_i h_i ⟨v, v⟩_{B_i}`, when each `B_i`
  is symmetric and hyperbolic. `isHyperbolic_of_inh_pull` composes the two.
* `eigenvalue_le_one_of_irreducible`, `eq_smul_of_eigenvalue_one`: the Perron–Frobenius facts for
  a matrix `N` with nonnegative off-diagonal entries such that some shift `c • 1 + N` is
  irreducible, with a strictly positive eigenvector `h` for the eigenvalue `1`.
  `isHyperbolic_of_inh_pull_irreducible` is the induction step with these in place of its two
  eigenvalue hypotheses.
* `IsHyperbolic.pullback`: hyperbolicity is preserved by `B ↦ Tᵀ B T`.
* `isHyperbolic_onesTwo`: a check that the hypotheses of the induction step can be met at once.
  For the all-ones `2 × 2` matrix `J`, `h = (1, 1)` and both lower matrices `J/2`, they hold,
  and the step proves that `J` is hyperbolic.

## The proofs

**Negative semidefinite in the complement implies hyperbolic** ([CP22, Lem 3.5], [SvH19,
Lem 2.9]). Let `⟨w, Mw⟩ > 0`. Then `⟨w, Mg⟩ ≠ 0`, and `z := v − a w` with
`a = ⟨v, Mg⟩ / ⟨w, Mg⟩` satisfies `⟨z, Mg⟩ = 0`, so `⟨z, Mz⟩ ≤ 0`. By symmetry of `⟨·, ·⟩_M`,
`⟨z, Mz⟩ = ⟨v, Mv⟩ − 2a⟨v, Mw⟩ + a²⟨w, Mw⟩`, and `2a⟨v, Mw⟩ − a²⟨w, Mw⟩ ≤ ⟨v, Mw⟩² / ⟨w, Mw⟩`
because `(⟨v, Mw⟩ − a⟨w, Mw⟩)² ≥ 0`. So `⟨w, Mw⟩ ⟨v, Mv⟩ ≤ ⟨v, Mw⟩²`.

**Hyperbolic implies parallel.** Two nonzero eigenvectors `v`, `w` with eigenvalues `λ`, `μ > 0`
have `⟨w, Mw⟩ = μ ‖w‖² > 0`, so `⟨v, Mw⟩² ≥ λμ‖v‖²‖w‖² > 0`; as `⟨v, Mw⟩ = μ⟨v, w⟩` and
`⟨v, Mw⟩ = ⟨w, Mv⟩ = λ⟨v, w⟩`, first `λ = μ`. If `v` were not a multiple of `w`, the component
`u` of `v` orthogonal to `w` would be a nonzero eigenvector for `λ` with `⟨u, Mw⟩ = 0`, and the
inequality for the pair `(u, w)` would read `0 ≥ λμ‖u‖²‖w‖² > 0`.

**Parallel implies negative semidefinite in the complement.** By the spectral theorem for real
symmetric matrices (`rayleigh_identity`), `⟨v, Mv⟩ = ∑_i λ_i ⟨e_i, v⟩²` for the eigenvalues `λ_i`
and orthonormal eigenvectors `e_i`. If no `λ_i` is positive, take `g = 0`. Otherwise take
`g = e_{i₀}` with `λ_{i₀} > 0`: `⟨v, Mg⟩ = λ_{i₀} ⟨e_{i₀}, v⟩`, so `⟨v, Mg⟩ = 0` removes the term
`i₀`; and for every other `i` with `λ_i > 0`, `e_i` is a multiple of `g`, so that term vanishes too.

**The induction step** ([CP22, proof of Thm 3.4]). Let `δ_i := √((Mh)_i / h_i)`, and let `S` be the
symmetric matrix `S_{ij} = M_{ij} / (δ_i δ_j)`. With `E v := (δ_i v_i)_i`,
`⟨Ev, Ew⟩_S = ⟨v, w⟩_M`, `S (Ev) = E (Nv)`, and `(S (Ev)) ⬝ᵥ (S (Ev)) = ∑_i (Mv)_i² δ_i⁻²`; so
the hypothesis (3.3) reads `⟨x, x⟩_S ≤ ‖Sx‖²`, `Eh` is an eigenvector of `S` for the eigenvalue
`1`, and the two eigenvalue hypotheses carry over to `S`. For every eigenvector `e_i` of `S`,
`λ_i ≤ λ_i²` and `λ_i ≤ 1`, so `λ_i ≤ 0` or `λ_i = 1`; and if `λ_i = 1` then `e_i` is a multiple
of `Eh`, so `⟨e_i, v⟩ = 0` whenever `v ⊥ Eh`. Hence `⟨v, v⟩_S ≤ 0` for `v ⊥ Eh`
(`nonpos_of_orthogonal`), which is the complement condition for `M` with `g = h`, since
`⟨Ev, Eh⟩ = ∑_i (Mh)_i v_i = ⟨v, Mh⟩`. The first part gives that `M` is hyperbolic.

**The Perron–Frobenius facts.** Let `P := c • 1 + N`; it is nonnegative and irreducible,
`Ph = (c+1)h` and `Pv = (c+λ)v`. For an index `i₁` where `|v_i| / h_i` is largest,
`|v_j| ≤ (|v_{i₁}| / h_{i₁}) h_j` for all `j`, so
`|c+λ| |v_{i₁}| ≤ ∑_j P_{i₁j} |v_j| ≤ (|v_{i₁}| / h_{i₁}) (Ph)_{i₁} = (c+1) |v_{i₁}|`, and
`λ ≤ 1`. For the second, if the eigenvector `w` for `1` is not a multiple of `h`, one of `w`, `−w`
has a negative coordinate; with `t` the least `h_i / |w_i|` over the negative coordinates, the
vector `z = h + t w` is nonnegative, nonzero, and has a zero coordinate, and `Pz = (c+1)z`. For
some `k > 0`, `(P^k)_{i₁ i₂} > 0` at a zero coordinate `i₁` of `z` and a positive coordinate
`i₂`, so `(P^k z)_{i₁} > 0`: a contradiction.

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §3.2:
"(Hyp) `⟨v, Mw⟩² ≥ ⟨v, Mv⟩⟨w, Mw⟩` for every `v, w ∈ ℝᵈ`, such that `⟨w, Mw⟩ > 0`." §3.3:
"A symmetric matrix `M` satisfies (NDC) if (NDC) There exists `g ∈ ℝᵈ` s.t. `∀ v ∈ ℝᵈ`,
`⟨v, Mg⟩ = 0 ⟹ ⟨v, Mv⟩ ≤ 0`." "**Lemma 3.5.** Let `M` be a self-adjoint operator on `ℝᵈ` for an
inner product `⟨·, ·⟩`. Then: `M` satisfies (Hyp) ⟺ `M` satisfies (NDC) ⟺ `M` satisfies (OPE).",
where "(OPE) `M` has at most one positive eigenvalue (counting multiplicity)". §3.4, proof of
Theorem 3.4: "Let `D := (D_{ij})` be the `d × d` diagonal matrix given by `D_{ii} := (Mh)_i / h_i`."
"Let `N := D⁻¹ M`." "A direct calculation shows that `h` is an eigenvector of `N` for eigenvalue
`λ = 1`. Since `M` is an irreducible matrix and `h` is a strictly positive vector, it then follows
from the Perron–Frobenius theorem that `λ = 1` is the largest real eigenvalue of `N`, and that it has
multiplicity one." "(3.2) `(Mv)_i² ≥ ⟨T_{⟨i⟩} v, M_{⟨i⟩} T_{⟨i⟩} v⟩ ⟨T_{⟨i⟩} h, M_{⟨i⟩} T_{⟨i⟩} h⟩`",
"Here (Hyp) can be applied since `⟨T_{⟨i⟩} h, M_{⟨i⟩} T_{⟨i⟩} h⟩ = (Mh)_i > 0`", and "(3.3)
`⟨Nv, Nv⟩_D ≥ ∑_i h_i ⟨T_{⟨i⟩} v, M_{⟨i⟩} T_{⟨i⟩} v⟩ ≥_(Pull) ⟨v, Mv⟩ = ⟨v, Nv⟩_D`."

[SvH19] Y. Shenfeld, R. van Handel, *Mixed volumes and the Bochner method*, arXiv:1811.08710v4,
Lemma 2.9: "Let `A` be a symmetric matrix. Then the following conditions are equivalent:
1. `⟨x, Ay⟩² ≥ ⟨x, Ax⟩⟨y, Ay⟩` for all `x, y` such that `⟨y, Ay⟩ ≥ 0`. 2. There exists a vector `w`
such that `⟨x, Ax⟩ ≤ 0` for all `x` such that `⟨x, Aw⟩ = 0`. 3. The positive eigenspace of `A` has
dimension at most one."

Mathlib at the pinned commit has the spectral theorem for Hermitian matrices
(`Matrix.IsHermitian.eigenvectorBasis`) and the irreducibility of nonnegative matrices
(`Matrix.IsIrreducible`), but no Perron–Frobenius theorem; the two facts that [CP22] cites are
proved here from the irreducibility of the shifted matrix.
-/

namespace PosetSharedMiddle

open Matrix

/-! ### The bilinear form of a matrix -/

section Bform

variable {d : Type*} [Fintype d]

/-- The bilinear form of a real square matrix `M`: `⟨v, w⟩_M = v ⬝ᵥ (M *ᵥ w)`. -/
def bform (M : Matrix d d ℝ) (v w : d → ℝ) : ℝ := v ⬝ᵥ (M *ᵥ w)

theorem bform_apply (M : Matrix d d ℝ) (v w : d → ℝ) :
    bform M v w = ∑ i, v i * ∑ j, M i j * w j := by
  simp [bform, Matrix.mulVec, dotProduct]

theorem bform_comm {M : Matrix d d ℝ} (hM : Mᵀ = M) (v w : d → ℝ) : bform M v w = bform M w v := by
  rw [bform, bform, ← hM, Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, hM]

theorem bform_add_left (M : Matrix d d ℝ) (v₁ v₂ w : d → ℝ) :
    bform M (v₁ + v₂) w = bform M v₁ w + bform M v₂ w := by
  simp [bform]

theorem bform_add_right (M : Matrix d d ℝ) (v w₁ w₂ : d → ℝ) :
    bform M v (w₁ + w₂) = bform M v w₁ + bform M v w₂ := by
  simp [bform, Matrix.mulVec_add, dotProduct_add]

theorem bform_sub_left (M : Matrix d d ℝ) (v₁ v₂ w : d → ℝ) :
    bform M (v₁ - v₂) w = bform M v₁ w - bform M v₂ w := by
  simp [bform]

theorem bform_sub_right (M : Matrix d d ℝ) (v w₁ w₂ : d → ℝ) :
    bform M v (w₁ - w₂) = bform M v w₁ - bform M v w₂ := by
  simp [bform, Matrix.mulVec_sub, dotProduct_sub]

theorem bform_smul_left (M : Matrix d d ℝ) (a : ℝ) (v w : d → ℝ) :
    bform M (a • v) w = a * bform M v w := by
  simp [bform]

theorem bform_smul_right (M : Matrix d d ℝ) (a : ℝ) (v w : d → ℝ) :
    bform M v (a • w) = a * bform M v w := by
  simp [bform, Matrix.mulVec_smul, dotProduct_smul]

theorem bform_one [DecidableEq d] (v w : d → ℝ) : bform (1 : Matrix d d ℝ) v w = v ⬝ᵥ w := by
  simp [bform]

/-- If `w` is an eigenvector of `M` for `μ`, then `⟨v, w⟩_M = μ ⟨v, w⟩`. -/
theorem bform_mulVec_self (M : Matrix d d ℝ) {w : d → ℝ} {μ : ℝ} (hw : M *ᵥ w = μ • w)
    (v : d → ℝ) : bform M v w = μ * (v ⬝ᵥ w) := by
  rw [bform, hw, dotProduct_smul, smul_eq_mul]

theorem bform_pullback {d' : Type*} [Fintype d'] [DecidableEq d] (B : Matrix d' d' ℝ)
    (T : Matrix d' d ℝ) (v w : d → ℝ) :
    bform (Tᵀ * B * T) v w = bform B (T *ᵥ v) (T *ᵥ w) := by
  have h1 : (Tᵀ * B * T) *ᵥ w = Tᵀ *ᵥ (B *ᵥ (T *ᵥ w)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [bform, bform, h1, Matrix.dotProduct_mulVec v, Matrix.dotProduct_mulVec (T *ᵥ v),
    Matrix.vecMul_transpose, Matrix.dotProduct_mulVec (T *ᵥ v)]

end Bform

/-! ### Hyperbolic matrices -/

section Hyperbolic

variable {d : Type*} [Fintype d]

/-- **A hyperbolic matrix** ([CP22, (Hyp)], [SvH19, Lem 2.9(1)]): `⟨v, Mw⟩² ≥ ⟨v, Mv⟩ ⟨w, Mw⟩`
whenever `⟨w, Mw⟩ > 0`. -/
def IsHyperbolic (M : Matrix d d ℝ) : Prop :=
  ∀ v w : d → ℝ, 0 < bform M w w → bform M v w ^ 2 ≥ bform M v v * bform M w w

/-- A matrix whose form is negative semidefinite is hyperbolic: the hypothesis of (Hyp) never
holds. -/
theorem isHyperbolic_of_nonpos {M : Matrix d d ℝ} (h : ∀ v, bform M v v ≤ 0) : IsHyperbolic M :=
  fun _ w hw => absurd (h w) (not_le.mpr hw)

/-- Hyperbolicity is preserved by a pullback `B ↦ Tᵀ B T`. -/
theorem IsHyperbolic.pullback {d' : Type*} [Fintype d'] [DecidableEq d] {B : Matrix d' d' ℝ}
    (h : IsHyperbolic B) (T : Matrix d' d ℝ) : IsHyperbolic (Tᵀ * B * T) := by
  intro v w hw
  simp only [bform_pullback] at hw ⊢
  exact h (T *ᵥ v) (T *ᵥ w) hw

theorem dotProduct_pos_of_ne_zero {v : d → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  unfold dotProduct
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
    ⟨a, Finset.mem_univ a, mul_self_pos.mpr ha⟩

/-- **[CP22, Lem 3.5], [SvH19, Lem 2.9]: (NDC) implies (Hyp).** If for some `g`, `⟨v, Mg⟩ = 0`
implies `⟨v, Mv⟩ ≤ 0` for all `v`, then the symmetric matrix `M` is hyperbolic. -/
theorem isHyperbolic_of_complement {M : Matrix d d ℝ} (hM : Mᵀ = M)
    (h : ∃ g : d → ℝ, ∀ v : d → ℝ, bform M v g = 0 → bform M v v ≤ 0) : IsHyperbolic M := by
  obtain ⟨g, hg⟩ := h
  intro v w hw
  have hwg : bform M w g ≠ 0 := fun h0 => absurd (hg w h0) (not_le.mpr hw)
  set a := bform M v g / bform M w g with ha
  have hz0 : bform M (v - a • w) g = 0 := by
    rw [bform_sub_left, bform_smul_left, ha, div_mul_cancel₀ _ hwg, sub_self]
  have hz := hg (v - a • w) hz0
  simp only [bform_sub_left, bform_sub_right, bform_smul_left, bform_smul_right] at hz
  rw [bform_comm hM w v] at hz
  have hsq : (bform M v w - a * bform M w w) ^ 2 ≥ 0 := sq_nonneg _
  have hz' : bform M v v ≤ 2 * a * bform M v w - a ^ 2 * bform M w w := by
    have hnonneg : 0 ≤ a ^ 2 * bform M w w := mul_nonneg (sq_nonneg a) hw.le
    nlinarith
  have hcb : bform M w w * bform M v v ≤
      bform M w w * (2 * a * bform M v w - a ^ 2 * bform M w w) :=
    mul_le_mul_of_nonneg_left hz' hw.le
  nlinarith

/-- **[SvH19, Lem 2.9], (1) implies (3).** For a hyperbolic symmetric matrix, any two nonzero
eigenvectors with positive eigenvalues are parallel: the positive eigenspace has dimension at most
one ([CP22, (OPE)]). -/
theorem IsHyperbolic.eigenvectors_parallel {M : Matrix d d ℝ} (hM : Mᵀ = M) (h : IsHyperbolic M)
    {v w : d → ℝ} {μ ν : ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (hvm : M *ᵥ v = μ • v)
    (hwm : M *ᵥ w = ν • w) (hμ : 0 < μ) (hν : 0 < ν) : ∃ c : ℝ, v = c • w := by
  have hv2 : 0 < v ⬝ᵥ v := dotProduct_pos_of_ne_zero hv
  have hw2 : 0 < w ⬝ᵥ w := dotProduct_pos_of_ne_zero hw
  have hww : bform M w w = ν * (w ⬝ᵥ w) := bform_mulVec_self M hwm w
  have hkey := h v w (by rw [hww]; positivity)
  have hμν : μ = ν := by
    have hvw : v ⬝ᵥ w ≠ 0 := by
      intro h0
      rw [bform_mulVec_self M hwm v, h0, mul_zero, zero_pow two_ne_zero,
        bform_mulVec_self M hvm v, hww] at hkey
      have hpos : 0 < μ * (v ⬝ᵥ v) * (ν * (w ⬝ᵥ w)) := by positivity
      linarith
    have h1 : bform M v w = ν * (v ⬝ᵥ w) := bform_mulVec_self M hwm v
    have h2 : bform M v w = μ * (v ⬝ᵥ w) := by
      rw [bform_comm hM v w, bform_mulVec_self M hvm w, dotProduct_comm w v]
    have h3 : (ν - μ) * (v ⬝ᵥ w) = 0 := by
      rw [sub_mul]
      linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h hvw
  by_contra! hne
  set b := v ⬝ᵥ w / (w ⬝ᵥ w) with hb
  have hu0 : (v - b • w) ⬝ᵥ w = 0 := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hb, div_mul_cancel₀ _ (ne_of_gt hw2)]
    ring
  have hum : M *ᵥ (v - b • w) = μ • (v - b • w) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hvm, hwm, smul_smul, smul_sub, smul_smul, mul_comm,
      ← hμν]
  have hun : v - b • w ≠ 0 := fun h0 => hne b (sub_eq_zero.mp h0)
  have hu2 : 0 < (v - b • w) ⬝ᵥ (v - b • w) := dotProduct_pos_of_ne_zero hun
  have hpos : 0 < μ * ((v - b • w) ⬝ᵥ (v - b • w)) * (ν * (w ⬝ᵥ w)) := by
    positivity
  have hfin := h (v - b • w) w (by rw [hww]; positivity)
  rw [bform_mulVec_self M hwm (v - b • w), hu0, mul_zero, zero_pow two_ne_zero,
    bform_mulVec_self M hum (v - b • w), hww] at hfin
  linarith

end Hyperbolic

/-! ### Hyperbolic matrices and their eigenvalues -/

section Spectral

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem mulVec_eq_sum_smul {m n : Type*} [Fintype n] [DecidableEq n] (M : Matrix m n ℝ)
    (y : n → ℝ) : M *ᵥ y = ∑ i, y i • (fun k => M k i) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symmetric_eigvec_orthonormal (S : Matrix d d ℝ) (hS : S.IsHermitian) (i j : d) :
    (hS.eigenvectorBasis i).ofLp ⬝ᵥ (hS.eigenvectorBasis j).ofLp = if i = j then 1 else 0 := by
  have hU : (hS.eigenvectorUnitary : Matrix d d ℝ) ∈ Matrix.unitaryGroup d ℝ :=
    hS.eigenvectorUnitary.2
  have h1 : star ((hS.eigenvectorUnitary : Matrix d d ℝ)) * (hS.eigenvectorUnitary : Matrix d d ℝ)
      = 1 := (Unitary.mem_iff.mp hU).1
  have h2 := congrFun (congrFun h1 i) j
  simp only [Matrix.mul_apply, Matrix.one_apply] at h2
  simpa [dotProduct, hS.eigenvectorUnitary_apply] using h2

theorem symmetric_eigvec_ne_zero (S : Matrix d d ℝ) (hS : S.IsHermitian) (i : d) :
    (hS.eigenvectorBasis i).ofLp ≠ 0 := by
  intro h
  have h2 := symmetric_eigvec_orthonormal S hS i i
  rw [h] at h2
  simp only [ite_eq_left] at h2
  simp [dotProduct] at h2

/-- **The spectral theorem for a real symmetric matrix, as a Rayleigh identity**: for the
eigenvalues `λ_i` of `S` and its orthonormal eigenvectors `e_i`, `⟨v, Sv⟩ = ∑_i λ_i ⟨e_i, v⟩²`. -/
theorem rayleigh_identity (S : Matrix d d ℝ) (hS : S.IsHermitian) (w : d → ℝ) :
    w ⬝ᵥ (S *ᵥ w) = ∑ i, hS.eigenvalues i * ((hS.eigenvectorBasis i).ofLp ⬝ᵥ w) ^ 2 := by
  have hU : (hS.eigenvectorUnitary : Matrix d d ℝ) ∈ Matrix.unitaryGroup d ℝ :=
    hS.eigenvectorUnitary.2
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hU
  have hst : star ((hS.eigenvectorUnitary : Matrix d d ℝ)) =
      (hS.eigenvectorUnitary : Matrix d d ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hwU : (hS.eigenvectorUnitary : Matrix d d ℝ) *ᵥ
      ((hS.eigenvectorUnitary : Matrix d d ℝ)ᵀ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, ← hst, h2, Matrix.one_mulVec]
  have hy : ∀ i, ((hS.eigenvectorUnitary : Matrix d d ℝ)ᵀ *ᵥ w) i =
      (hS.eigenvectorBasis i).ofLp ⬝ᵥ w := by
    intro i
    show (fun j => (hS.eigenvectorUnitary : Matrix d d ℝ)ᵀ i j) ⬝ᵥ w = _
    rw [hS.eigenvectorUnitary_transpose_apply]
  have hcol : (hS.eigenvectorUnitary : Matrix d d ℝ) *ᵥ
      ((hS.eigenvectorUnitary : Matrix d d ℝ)ᵀ *ᵥ w) =
      ∑ i, ((hS.eigenvectorBasis i).ofLp ⬝ᵥ w) • (hS.eigenvectorBasis i).ofLp := by
    rw [mulVec_eq_sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy i]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hS.eigenvectorUnitary_apply]
  have hexp : w = ∑ i, ((hS.eigenvectorBasis i).ofLp ⬝ᵥ w) • (hS.eigenvectorBasis i).ofLp := by
    conv_lhs => rw [← hwU, hcol]
  have hSw : S *ᵥ w = ∑ i, (hS.eigenvalues i * ((hS.eigenvectorBasis i).ofLp ⬝ᵥ w)) •
      (hS.eigenvectorBasis i).ofLp := by
    conv_lhs => rw [hexp]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hS.mulVec_eigenvectorBasis, smul_smul,
      mul_comm]
  rw [hSw, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring

/-- **[SvH19, Lem 2.9], (3) implies (2).** If any two nonzero eigenvectors of the symmetric matrix
`M` with positive eigenvalues are parallel, then there is a vector `g` such that `⟨v, Mg⟩ = 0`
implies `⟨v, Mv⟩ ≤ 0` for all `v`. -/
theorem complement_of_eigenvectors_parallel {M : Matrix d d ℝ} (hM : Mᵀ = M)
    (hpar : ∀ (v w : d → ℝ) (μ ν : ℝ), v ≠ 0 → w ≠ 0 → M *ᵥ v = μ • v → M *ᵥ w = ν • w →
      0 < μ → 0 < ν → ∃ c : ℝ, v = c • w) :
    ∃ g : d → ℝ, ∀ v : d → ℝ, bform M v g = 0 → bform M v v ≤ 0 := by
  have hS : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  by_cases hpos : ∃ i, 0 < hS.eigenvalues i
  · obtain ⟨i₀, hμ₀⟩ := hpos
    refine ⟨(hS.eigenvectorBasis i₀).ofLp, fun v hv => ?_⟩
    have hv0 : (hS.eigenvectorBasis i₀).ofLp ⬝ᵥ v = 0 := by
      rw [bform_mulVec_self M (hS.mulVec_eigenvectorBasis i₀) v, dotProduct_comm] at hv
      exact (mul_eq_zero.mp hv).resolve_left (ne_of_gt hμ₀)
    rw [bform, rayleigh_identity M hS]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hμi : 0 < hS.eigenvalues i
    · obtain ⟨c, hc⟩ := hpar (hS.eigenvectorBasis i).ofLp (hS.eigenvectorBasis i₀).ofLp
        (hS.eigenvalues i) (hS.eigenvalues i₀) (symmetric_eigvec_ne_zero M hS i)
        (symmetric_eigvec_ne_zero M hS i₀) (hS.mulVec_eigenvectorBasis i)
        (hS.mulVec_eigenvectorBasis i₀) hμi hμ₀
      rw [hc, smul_dotProduct, smul_eq_mul, hv0, mul_zero]
      simp
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hμi) (sq_nonneg _)
  · refine ⟨0, fun v _ => ?_⟩
    rw [bform, rayleigh_identity M hS]
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt fun hlt => hpos ⟨i, hlt⟩) (sq_nonneg _)

/-- **[CP22, Lem 3.5], [SvH19, Lem 2.9]**: a real symmetric matrix is hyperbolic if and only if
any two nonzero eigenvectors with positive eigenvalues are parallel ([CP22, (OPE)], [SvH19,
Lem 2.9(3)]). -/
theorem isHyperbolic_iff_eigenvectors_parallel {M : Matrix d d ℝ} (hM : Mᵀ = M) :
    IsHyperbolic M ↔ ∀ (v w : d → ℝ) (μ ν : ℝ), v ≠ 0 → w ≠ 0 → M *ᵥ v = μ • v →
      M *ᵥ w = ν • w → 0 < μ → 0 < ν → ∃ c : ℝ, v = c • w :=
  ⟨fun h _ _ _ _ => h.eigenvectors_parallel hM,
    fun h => isHyperbolic_of_complement hM (complement_of_eigenvectors_parallel hM h)⟩

/-- **[CP22, Lem 3.5], [SvH19, Lem 2.9]**: a real symmetric matrix is hyperbolic if and only if
its form is negative semidefinite in the complement of some vector ([CP22, (NDC)], [SvH19,
Lem 2.9(2)]). -/
theorem isHyperbolic_iff_complement {M : Matrix d d ℝ} (hM : Mᵀ = M) :
    IsHyperbolic M ↔ ∃ g : d → ℝ, ∀ v : d → ℝ, bform M v g = 0 → bform M v v ≤ 0 :=
  ⟨fun h => complement_of_eigenvectors_parallel hM (fun _ _ _ _ => h.eigenvectors_parallel hM),
    isHyperbolic_of_complement hM⟩

/-- **The claim in the proof of [CP22, Thm 3.4]**, for a symmetric matrix `S` in the standard
inner product. If `⟨x, x⟩_S ≤ ‖Sx‖²` for all `x`, every nonzero eigenvector of `S`
has eigenvalue at most `1`, and every eigenvector of `S` for the eigenvalue `1` is a multiple of
`g`, then `⟨v, v⟩_S ≤ 0` for every `v` orthogonal to `g`. -/
theorem nonpos_of_orthogonal (S : Matrix d d ℝ) (g : d → ℝ) (hSymm : Sᵀ = S)
    (hb : ∀ v : d → ℝ, bform S v v ≤ (S *ᵥ v) ⬝ᵥ (S *ᵥ v))
    (htop : ∀ (v : d → ℝ) (μ : ℝ), v ≠ 0 → S *ᵥ v = μ • v → μ ≤ 1)
    (hsimple : ∀ v : d → ℝ, S *ᵥ v = v → ∃ c : ℝ, v = c • g)
    (v : d → ℝ) (hv : v ⬝ᵥ g = 0) : bform S v v ≤ 0 := by
  have hS : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  rw [bform, rayleigh_identity S hS]
  refine Finset.sum_nonpos fun i _ => ?_
  have he : S *ᵥ (hS.eigenvectorBasis i).ofLp = hS.eigenvalues i • (hS.eigenvectorBasis i).ofLp :=
    hS.mulVec_eigenvectorBasis i
  have hee : (hS.eigenvectorBasis i).ofLp ⬝ᵥ (hS.eigenvectorBasis i).ofLp = 1 := by
    rw [symmetric_eigvec_orthonormal S hS i i]
    simp only [ite_eq_left]
  have hb1 : bform S (hS.eigenvectorBasis i).ofLp (hS.eigenvectorBasis i).ofLp =
      hS.eigenvalues i := by
    rw [bform, he, dotProduct_smul, smul_eq_mul, hee, mul_one]
  have hb2 : (S *ᵥ (hS.eigenvectorBasis i).ofLp) ⬝ᵥ (S *ᵥ (hS.eigenvectorBasis i).ofLp) =
      hS.eigenvalues i ^ 2 := by
    rw [he, dotProduct_smul, smul_eq_mul, smul_dotProduct, smul_eq_mul, hee, mul_one, sq]
  have hb' : hS.eigenvalues i ≤ hS.eigenvalues i ^ 2 := by
    have := hb (hS.eigenvectorBasis i).ofLp
    rw [hb1, hb2] at this
    exact this
  have htop' : hS.eigenvalues i ≤ 1 :=
    htop (hS.eigenvectorBasis i).ofLp (hS.eigenvalues i) (symmetric_eigvec_ne_zero S hS i) he
  by_cases h1 : hS.eigenvalues i = 1
  · rw [h1, one_smul] at he
    obtain ⟨c, hc⟩ := hsimple (hS.eigenvectorBasis i).ofLp he
    rw [hc, smul_dotProduct, smul_eq_mul, dotProduct_comm g v, hv, mul_zero]
    simp
  · have hle : hS.eigenvalues i ≤ 0 := by
      by_contra! hgt
      have : 1 ≤ hS.eigenvalues i := by nlinarith [hb']
      exact h1 (le_antisymm htop' this)
    exact mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)

end Spectral

/-! ### The Perron–Frobenius facts -/

section Perron

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A nonnegative irreducible matrix has no nonnegative nonzero eigenvector with a zero
coordinate. -/
theorem false_of_nonneg_eigenvector_zero_coord (P : Matrix d d ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hirr : P.IsIrreducible) {z : d → ℝ} {ρ : ℝ} (hPz : P *ᵥ z = ρ • z) (hz0 : ∀ i, 0 ≤ z i)
    (hzne : z ≠ 0) (hz : ∃ i, z i = 0) : False := by
  have hpow : ∀ k : ℕ, P ^ k *ᵥ z = ρ ^ k • z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hPz, smul_smul, ← pow_succ]
  obtain ⟨i₁, hz1⟩ := hz
  obtain ⟨i₂, hi₂⟩ : ∃ i, 0 < z i := by
    obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp hzne
    have hi₂' : z i₂ ≠ 0 := hi₂
    exact ⟨i₂, lt_of_le_of_ne (hz0 i₂) fun heq => hi₂' heq.symm⟩
  obtain ⟨k, hk0, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hP).mp hirr i₁ i₂
  have h1 : 0 < (P ^ k *ᵥ z) i₁ := by
    rw [Matrix.mulVec, dotProduct]
    refine lt_of_lt_of_le (mul_pos hk hi₂)
      (Finset.single_le_sum (fun j _ => mul_nonneg (Matrix.pow_apply_nonneg hP k i₁ j) (hz0 j))
        (Finset.mem_univ i₂))
  rw [hpow k, Pi.smul_apply, smul_eq_mul, hz1, mul_zero] at h1
  exact lt_irrefl 0 h1

theorem shift_mulVec (c : ℝ) (N : Matrix d d ℝ) {x : d → ℝ} {μ : ℝ} (hx : N *ᵥ x = μ • x) :
    (c • (1 : Matrix d d ℝ) + N) *ᵥ x = (c + μ) • x := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hx, add_smul]

theorem shift_mulVec_one (c : ℝ) (N : Matrix d d ℝ) {x : d → ℝ} (hx : N *ᵥ x = x) :
    (c • (1 : Matrix d d ℝ) + N) *ᵥ x = (c + 1) • x :=
  shift_mulVec c N (by rw [one_smul]; exact hx)

/-- **The first Perron–Frobenius fact** ([CP22, proof of Thm 3.4]: "`λ = 1` is the largest real
eigenvalue of `N`"). Let `N` have a strictly positive eigenvector `h` for the eigenvalue `1`, and
suppose some shift `c • 1 + N` is nonnegative and irreducible. Then every real eigenvalue of `N`
is at most `1`. -/
theorem eigenvalue_le_one_of_irreducible (N : Matrix d d ℝ) (h : d → ℝ) (hh : ∀ i, 0 < h i)
    (hNh : N *ᵥ h = h) (hirr : ∃ c : ℝ, (c • (1 : Matrix d d ℝ) + N).IsIrreducible)
    (v : d → ℝ) (μ : ℝ) (hv : v ≠ 0) (hev : N *ᵥ v = μ • v) : μ ≤ 1 := by
  obtain ⟨c, hc⟩ := hirr
  have hPnn : ∀ i j, 0 ≤ (c • (1 : Matrix d d ℝ) + N) i j := hc.nonneg
  have hPh : ((c • (1 : Matrix d d ℝ)) + N) *ᵥ h = (c + 1) • h := shift_mulVec_one c N hNh
  have hPv : ((c • (1 : Matrix d d ℝ)) + N) *ᵥ v = (c + μ) • v := shift_mulVec c N hev
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  obtain ⟨i₁, _, hi₁⟩ :=
    Finset.exists_max_image Finset.univ (fun i => |v i| / h i) ⟨i₀, Finset.mem_univ i₀⟩
  have hi₁pos : 0 < |v i₁| / h i₁ :=
    lt_of_lt_of_le (div_pos (abs_pos.mpr hi₀) (hh i₀)) (hi₁ i₀ (Finset.mem_univ i₀))
  have hi₁abs : 0 < |v i₁| := by
    by_contra! h0
    have h0' : |v i₁| = 0 := le_antisymm h0 (abs_nonneg _)
    rw [h0'] at hi₁pos
    simp at hi₁pos
  have hbound : ∀ i, |v i| ≤ (|v i₁| / h i₁) * h i := by
    intro i
    have := hi₁ i (Finset.mem_univ i)
    rw [div_le_iff₀ (hh i)] at this
    exact this
  have hh₁ : h i₁ ≠ 0 := (hh i₁).ne'
  have key : |c + μ| * |v i₁| ≤ (c + 1) * |v i₁| := by
    calc |c + μ| * |v i₁| = |(((c • (1 : Matrix d d ℝ)) + N) *ᵥ v) i₁| := by
          rw [hPv]; simp
      _ = |∑ j, (c • (1 : Matrix d d ℝ) + N) i₁ j * v j| := by
          simp only [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j, |(c • (1 : Matrix d d ℝ) + N) i₁ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, (c • (1 : Matrix d d ℝ) + N) i₁ j * |v j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hPnn i₁ j)]
      _ ≤ ∑ j, (c • (1 : Matrix d d ℝ) + N) i₁ j * ((|v i₁| / h i₁) * h j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbound j) (hPnn i₁ j)
      _ = (|v i₁| / h i₁) * ∑ j, (c • (1 : Matrix d d ℝ) + N) i₁ j * h j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = (|v i₁| / h i₁) * ((c + 1) * h i₁) := by
          have hsum : ∑ j, (c • (1 : Matrix d d ℝ) + N) i₁ j * h j =
              (((c • (1 : Matrix d d ℝ)) + N) *ᵥ h) i₁ := by
            simp only [Matrix.mulVec, dotProduct]
          rw [hsum, hPh]
          simp
      _ = (c + 1) * |v i₁| := by field_simp
  have h2 : |c + μ| ≤ c + 1 := le_of_mul_le_mul_right key hi₁abs
  linarith [le_abs_self (c + μ)]

/-- **The second Perron–Frobenius fact** ([CP22, proof of Thm 3.4]: eigenvalue `1` "has
multiplicity one"). Let `N` have a strictly positive eigenvector `h` for the eigenvalue `1`, and
suppose some shift `c • 1 + N` is nonnegative and irreducible. Then every eigenvector of `N` for
the eigenvalue `1` is a multiple of `h`. -/
theorem eq_smul_of_eigenvalue_one (N : Matrix d d ℝ) (h : d → ℝ) (hh : ∀ i, 0 < h i)
    (hNh : N *ᵥ h = h) (hirr : ∃ c : ℝ, (c • (1 : Matrix d d ℝ) + N).IsIrreducible)
    (v : d → ℝ) (hev : N *ᵥ v = v) : ∃ c : ℝ, v = c • h := by
  by_contra! hne
  -- replace `v` by `v` or `-v`: an eigenvector for `1`, not a multiple of `h`, with a negative
  -- coordinate
  obtain ⟨w, ⟨i, hi⟩, hwm, hwne⟩ :
      ∃ w : d → ℝ, (∃ i, w i < 0) ∧ N *ᵥ w = w ∧ ¬ ∃ c : ℝ, w = c • h := by
    rcases Classical.em (∃ i, v i < 0) with hneg | hneg
    · exact ⟨v, hneg, hev, fun hmul => hmul.elim hne⟩
    · have hvge : ∀ i, 0 ≤ v i := fun i => le_of_not_gt fun hlt => hneg ⟨i, hlt⟩
      have hvne : v ≠ 0 := fun h0 => hne 0 (by rw [h0]; simp)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hvne
      refine ⟨-v, ⟨j, ?_⟩, ?_, ?_⟩
      · simpa using (lt_of_le_of_ne (hvge j) fun heq => hj heq.symm)
      · rw [Matrix.mulVec_neg, hev]
      · intro hmul
        obtain ⟨c, hc⟩ := hmul
        have hc' := congrArg (fun u : d → ℝ => -u) hc
        simp only [neg_neg, ← neg_smul] at hc'
        exact hne (-c) hc'
  obtain ⟨c, hc⟩ := hirr
  set P : Matrix d d ℝ := c • (1 : Matrix d d ℝ) + N with hP
  have hPnn : ∀ i j, 0 ≤ P i j := hc.nonneg
  have hPh : P *ᵥ h = (c + 1) • h := by
    rw [hP]
    exact shift_mulVec_one c N hNh
  set s : Finset d := Finset.univ.filter (fun i => w i < 0) with hs
  have hsne : s.Nonempty :=
    ⟨i, by rw [hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₁, hi₁mem, hi₁⟩ := Finset.exists_min_image s (fun i => h i / |w i|) hsne
  have hi₁neg : w i₁ < 0 := (Finset.mem_filter.mp hi₁mem).2
  set t := h i₁ / |w i₁| with ht
  have htpos : 0 < t := div_pos (hh i₁) (abs_pos.mpr (ne_of_lt hi₁neg))
  have hz : ∀ i, 0 ≤ h i + t * w i := by
    intro i
    by_cases his : i ∈ s
    · have hle := hi₁ i his
      have hwi : w i < 0 := (Finset.mem_filter.mp his).2
      rw [le_div_iff₀ (abs_pos.mpr (ne_of_lt hwi))] at hle
      rw [abs_of_neg hwi] at hle
      nlinarith [hle]
    · have hwi : 0 ≤ w i :=
        le_of_not_gt fun hlt => his (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      linarith [mul_nonneg htpos.le hwi, hh i]
  have hz1 : h i₁ + t * w i₁ = 0 := by
    have hw0 : w i₁ ≠ 0 := ne_of_lt hi₁neg
    have habs : |w i₁| = -w i₁ := abs_of_neg hi₁neg
    have h1 : h i₁ / |w i₁| * w i₁ = -h i₁ := by
      rw [habs, div_neg, neg_mul, div_mul_cancel₀ _ hw0]
    rw [ht, h1]
    ring
  have hzne : (fun i => h i + t * w i) ≠ 0 := by
    intro h0
    apply hwne
    refine ⟨-(1 / t), ?_⟩
    funext i
    have h0i : h i + t * w i = 0 := congrFun h0 i
    have hw : w i = -(h i / t) := by
      rw [← neg_div, eq_div_iff htpos.ne']
      linarith [h0i]
    simp only [Pi.smul_apply, smul_eq_mul, hw]
    ring
  obtain ⟨i₂, hi₂⟩ : ∃ i, 0 < h i + t * w i := by
    obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp hzne
    have hi₂' : h i₂ + t * w i₂ ≠ 0 := hi₂
    exact ⟨i₂, lt_of_le_of_ne (hz i₂) fun heq => hi₂' heq.symm⟩
  have hPz : P *ᵥ (fun i => h i + t * w i) = (c + 1) • (fun i => h i + t * w i) := by
    have hNz : N *ᵥ (h + t • w) = h + t • w := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hNh, hwm]
    show (c • (1 : Matrix d d ℝ) + N) *ᵥ (h + t • w) = (c + 1) • (h + t • w)
    exact shift_mulVec_one c N hNz
  exact false_of_nonneg_eigenvector_zero_coord P hPnn hc hPz hz hzne ⟨i₁, hz1⟩

end Perron

/-! ### The induction step of [CP22, Thm 3.4] -/

section LocalGlobal

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The matrix `N = diag(h_i / (Mh)_i) · M` of the proof of [CP22, Thm 3.4]: `D⁻¹ M` for
`D_{ii} = (Mh)_i / h_i`. -/
noncomputable def normalized (M : Matrix d d ℝ) (h : d → ℝ) : Matrix d d ℝ :=
  diagonal (fun i => h i / (M *ᵥ h) i) * M

theorem normalized_mulVec (M : Matrix d d ℝ) (h v : d → ℝ) (i : d) :
    (normalized M h *ᵥ v) i = h i / (M *ᵥ h) i * (M *ᵥ v) i := by
  rw [normalized, ← Matrix.mulVec_mulVec]
  exact Matrix.mulVec_diagonal _ _ _

theorem normalized_apply (M : Matrix d d ℝ) (h : d → ℝ) (i j : d) :
    normalized M h i j = h i / (M *ᵥ h) i * M i j := by
  simp [normalized]

/-- "A direct calculation shows that `h` is an eigenvector of `N` for eigenvalue `λ = 1`." -/
theorem normalized_mulVec_self (M : Matrix d d ℝ) (h : d → ℝ) (hMh : ∀ i, (M *ᵥ h) i ≠ 0) :
    normalized M h *ᵥ h = h := by
  funext i
  rw [normalized_mulVec, div_mul_cancel₀ _ (hMh i)]

omit [DecidableEq d] in
/-- **The inequality (3.3) of [CP22] from the inheritance and pullback properties.** If
`(Mv)_i = ⟨v, B_i h⟩_{B_i}` for all `v` and `i` (this is (Inh): `(Mv)_i = ⟨T_i v, M_i T_i h⟩`
for `B_i = T_iᵀ M_i T_i`), each `B_i` is hyperbolic, and
`⟨v, Mv⟩_M ≤ ∑_i h_i ⟨v, v⟩_{B_i}` for all `v` (this is (PullEq) or (Pull)), then
`⟨v, Mv⟩_M ≤ ∑_i (h_i / (Mh)_i) (Mv)_i²` for all `v`: "⟨Nv, Nv⟩_D ≥ ∑_i h_i ⟨T_i v, M_i T_i v⟩". -/
theorem bochner_of_inh_pull (M : Matrix d d ℝ) (h : d → ℝ) (hh : ∀ i, 0 < h i)
    (hMh : ∀ i, 0 < (M *ᵥ h) i) (B : d → Matrix d d ℝ)
    (hypB : ∀ i, IsHyperbolic (B i))
    (hinh : ∀ (v : d → ℝ) (i : d), (M *ᵥ v) i = bform (B i) v h)
    (hpull : ∀ v : d → ℝ, bform M v v ≤ ∑ i, h i * bform (B i) v v) :
    ∀ v : d → ℝ, bform M v v ≤ ∑ i, h i / (M *ᵥ h) i * (M *ᵥ v) i ^ 2 := by
  intro v
  refine le_trans (hpull v) (Finset.sum_le_sum fun i _ => ?_)
  have hkey := hypB i v h (by rw [← hinh h i]; exact hMh i)
  rw [← hinh h i] at hkey
  rw [hinh v i]
  have hpos : 0 ≤ h i / (M *ᵥ h) i := (div_pos (hh i) (hMh i)).le
  calc h i * bform (B i) v v = h i / (M *ᵥ h) i * ((M *ᵥ h) i * bform (B i) v v) := by
        field_simp [(hMh i).ne']
    _ ≤ h i / (M *ᵥ h) i * bform (B i) v h ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hkey]) hpos

/-- **The induction step of [CP22, Thm 3.4]** (the local–global principle, for a vertex whose
out-neighbors are sinks). Let `M` be symmetric, `h > 0`, `Mh > 0`, and let `N` be the normalized
matrix `normalized M h`, so that `Nh = h`. Suppose every nonzero eigenvector of `N` has eigenvalue
at most `1` and every eigenvector of `N` for `1` is a multiple of `h` (the Perron–Frobenius facts
that [CP22] cites), and `⟨v, Mv⟩_M ≤ ∑_i (h_i / (Mh)_i) (Mv)_i²` for all `v` (the inequality
(3.3)). Then `M` is hyperbolic. -/
theorem isHyperbolic_of_localGlobal (M : Matrix d d ℝ) (hM : Mᵀ = M) (h : d → ℝ)
    (hh : ∀ i, 0 < h i) (hMh : ∀ i, 0 < (M *ᵥ h) i)
    (htop : ∀ (v : d → ℝ) (μ : ℝ), v ≠ 0 → normalized M h *ᵥ v = μ • v → μ ≤ 1)
    (hsimple : ∀ v : d → ℝ, normalized M h *ᵥ v = v → ∃ c : ℝ, v = c • h)
    (hb : ∀ v : d → ℝ, bform M v v ≤ ∑ i, h i / (M *ᵥ h) i * (M *ᵥ v) i ^ 2) :
    IsHyperbolic M := by
  set D : d → ℝ := fun i => (M *ᵥ h) i / h i with hD
  have hDh : ∀ i, D i * h i = (M *ᵥ h) i := by
    intro i
    rw [hD]
    exact div_mul_cancel₀ _ (hh i).ne'
  set δ : d → ℝ := fun i => Real.sqrt (D i) with hδ
  have hδpos : ∀ i, 0 < δ i := fun i => Real.sqrt_pos.mpr (div_pos (hMh i) (hh i))
  have hδne : ∀ i, δ i ≠ 0 := fun i => ne_of_gt (hδpos i)
  have hδsq : ∀ i, δ i ^ 2 = D i := fun i => Real.sq_sqrt (div_nonneg (hMh i).le (hh i).le)
  have hMhδ : ∀ i, (M *ᵥ h) i = δ i ^ 2 * h i := by
    intro i
    rw [hδsq i]
    exact (hDh i).symm
  set E : (d → ℝ) → (d → ℝ) := fun v i => δ i * v i with hE
  set S : Matrix d d ℝ := Matrix.of fun i j => M i j / (δ i * δ j) with hS
  have hSsymm : Sᵀ = S := by
    ext i j
    simp only [hS, Matrix.transpose_apply, Matrix.of_apply]
    have hsym := congrFun (congrFun hM j) i
    simp only [Matrix.transpose_apply] at hsym
    rw [← hsym]
    ring
  have hSE : ∀ (v : d → ℝ) (i : d), (S *ᵥ E v) i = (M *ᵥ v) i / δ i := by
    intro v i
    simp only [hS, Matrix.mulVec, dotProduct, hE, Matrix.of_apply]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := hδne i
    have hj := hδne j
    field_simp
  -- the eigenvector equations, componentwise, for `S` and for `N`
  have hseq1 : ∀ (v : d → ℝ) (μ : ℝ) (i : d),
      (S *ᵥ E v) i = μ * (E v) i ↔ (M *ᵥ v) i = μ * δ i ^ 2 * v i := by
    intro v μ i
    rw [hSE v i]
    simp only [hE]
    constructor
    · intro h
      have h' := (div_eq_iff (hδne i)).mp h
      nlinarith [sq_nonneg (δ i)]
    · intro h
      have hi := hδne i
      field_simp
      nlinarith [sq_nonneg (δ i)]
  have hseq2 : ∀ (v : d → ℝ) (μ : ℝ) (i : d),
      (normalized M h *ᵥ v) i = μ * v i ↔ (M *ᵥ v) i = μ * δ i ^ 2 * v i := by
    intro v μ i
    rw [normalized_mulVec, hMhδ i]
    constructor
    · intro h
      have hi := hδne i
      have hn := (hh i).ne'
      have hm := (hMh i).ne'
      field_simp at h
      nlinarith [h]
    · intro h
      have hi := hδne i
      have hn := (hh i).ne'
      have hm := (hMh i).ne'
      field_simp
      nlinarith [h]
  have hEsurj : ∀ z : d → ℝ, E (fun i => z i / δ i) = z := by
    intro z
    funext i
    simp only [hE]
    field_simp [hδne i]
  have hE0 : E 0 = 0 := by
    funext i
    simp [hE]
  have hEb : ∀ v w : d → ℝ, bform S (E v) (E w) = bform M v w := by
    intro v w
    have hSEw : S *ᵥ E w = fun i => (M *ᵥ w) i / δ i := funext (hSE w)
    rw [bform, bform, hSEw]
    simp only [hE, dotProduct]
    calc ∑ i, δ i * v i * ((M *ᵥ w) i / δ i) = ∑ i, v i * (M *ᵥ w) i :=
          Finset.sum_congr rfl fun i _ => by field_simp [hδne i]
      _ = _ := rfl
  have hNh : normalized M h *ᵥ h = h := normalized_mulVec_self M h fun i => (hMh i).ne'
  have hSg : S *ᵥ E h = E h := by
    funext i
    have h1 : (normalized M h *ᵥ h) i = (1 : ℝ) * h i := by rw [congrFun hNh i, one_mul]
    have h2 := (hseq1 h 1 i).mpr ((hseq2 h 1 i).mp h1)
    rwa [one_mul] at h2
  have hbS : ∀ z : d → ℝ, bform S z z ≤ (S *ᵥ z) ⬝ᵥ (S *ᵥ z) := by
    intro z
    obtain ⟨v, rfl⟩ : ∃ v, E v = z := ⟨fun i => z i / δ i, hEsurj z⟩
    rw [hEb v v]
    simp only [hSE, dotProduct]
    refine le_trans (hb v) (Finset.sum_le_sum fun i _ => le_of_eq ?_)
    have hi := hδne i
    have hn := (hh i).ne'
    have hm := (hMh i).ne'
    rw [hMhδ i]
    field_simp
  have htopS : ∀ (z : d → ℝ) (μ : ℝ), z ≠ 0 → S *ᵥ z = μ • z → μ ≤ 1 := by
    intro z μ hz hev
    obtain ⟨v, rfl⟩ : ∃ v, E v = z := ⟨fun i => z i / δ i, hEsurj z⟩
    have hv : v ≠ 0 := by
      intro h0
      apply hz
      rw [h0, hE0]
    refine htop v μ hv ?_
    funext i
    show (normalized M h *ᵥ v) i = (μ • v) i
    rw [Pi.smul_apply, smul_eq_mul]
    exact (hseq2 v μ i).mpr ((hseq1 v μ i).mp (congrFun hev i))
  have hsimpleS : ∀ z : d → ℝ, S *ᵥ z = z → ∃ c : ℝ, z = c • E h := by
    intro z hev
    obtain ⟨v, rfl⟩ : ∃ v, E v = z := ⟨fun i => z i / δ i, hEsurj z⟩
    have hNv : normalized M h *ᵥ v = v := by
      funext i
      show (normalized M h *ᵥ v) i = v i
      rw [show v i = (1 : ℝ) * v i by ring]
      exact (hseq2 v 1 i).mpr ((hseq1 v 1 i).mp (by rw [congrFun hev i, one_mul]))
    obtain ⟨c, hc⟩ := hsimple v hNv
    refine ⟨c, ?_⟩
    rw [hc]
    funext i
    simp only [hE, Pi.smul_apply, smul_eq_mul]
    ring
  have hnonpos := nonpos_of_orthogonal S (E h) hSsymm hbS htopS hsimpleS
  apply isHyperbolic_of_complement hM
  refine ⟨h, fun v hv => ?_⟩
  have hz : (E v) ⬝ᵥ (E h) = 0 := by
    simp only [hE, dotProduct]
    calc ∑ i, δ i * v i * (δ i * h i) = ∑ i, v i * (M *ᵥ h) i :=
          Finset.sum_congr rfl fun i _ => by rw [hMhδ i]; ring
      _ = bform M v h := rfl
      _ = 0 := hv
  have hnp := hnonpos (E v) hz
  rwa [hEb v v] at hnp

/-- **The induction step of [CP22, Thm 3.4], in terms of the atlas properties.** Let `M` be
symmetric, `h > 0`, `Mh > 0`, and let `B_i` be symmetric hyperbolic matrices with
`(Mv)_i = ⟨v, B_i h⟩_{B_i}` (the inheritance property (Inh), with `B_i = T_iᵀ M_i T_i`) and
`⟨v, Mv⟩_M ≤ ∑_i h_i ⟨v, v⟩_{B_i}` (the pullback property (Pull); here `B_i = T_iᵀ M_i T_i` for
the symmetric `M_i` and the linear map `T_i`, so `B_i` is symmetric). If every nonzero eigenvector
of the normalized matrix `normalized M h` has eigenvalue at most `1`, and every eigenvector for
`1` is a multiple of `h`, then `M` is hyperbolic. -/
theorem isHyperbolic_of_inh_pull (M : Matrix d d ℝ) (hM : Mᵀ = M) (h : d → ℝ)
    (hh : ∀ i, 0 < h i) (hMh : ∀ i, 0 < (M *ᵥ h) i) (B : d → Matrix d d ℝ)
    (hypB : ∀ i, IsHyperbolic (B i))
    (hinh : ∀ (v : d → ℝ) (i : d), (M *ᵥ v) i = bform (B i) v h)
    (hpull : ∀ v : d → ℝ, bform M v v ≤ ∑ i, h i * bform (B i) v v)
    (htop : ∀ (v : d → ℝ) (μ : ℝ), v ≠ 0 → normalized M h *ᵥ v = μ • v → μ ≤ 1)
    (hsimple : ∀ v : d → ℝ, normalized M h *ᵥ v = v → ∃ c : ℝ, v = c • h) :
    IsHyperbolic M :=
  isHyperbolic_of_localGlobal M hM h hh hMh htop hsimple
    (bochner_of_inh_pull M h hh hMh B hypB hinh hpull)

/-- **The induction step of [CP22, Thm 3.4], with the Perron–Frobenius theorem.** As
`isHyperbolic_of_inh_pull`, with the two eigenvalue hypotheses replaced by the irreducibility of
a shift of the normalized matrix (the matrix `M` "is an irreducible matrix" of [CP22]). -/
theorem isHyperbolic_of_inh_pull_irreducible (M : Matrix d d ℝ) (hM : Mᵀ = M) (h : d → ℝ)
    (hh : ∀ i, 0 < h i) (hMh : ∀ i, 0 < (M *ᵥ h) i) (B : d → Matrix d d ℝ)
    (hypB : ∀ i, IsHyperbolic (B i))
    (hinh : ∀ (v : d → ℝ) (i : d), (M *ᵥ v) i = bform (B i) v h)
    (hpull : ∀ v : d → ℝ, bform M v v ≤ ∑ i, h i * bform (B i) v v)
    (hirr : ∃ c : ℝ, (c • (1 : Matrix d d ℝ) + normalized M h).IsIrreducible) :
    IsHyperbolic M :=
  isHyperbolic_of_inh_pull M hM h hh hMh B hypB hinh hpull
    (eigenvalue_le_one_of_irreducible _ h hh (normalized_mulVec_self M h fun i => (hMh i).ne') hirr)
    (eq_smul_of_eigenvalue_one _ h hh (normalized_mulVec_self M h fun i => (hMh i).ne') hirr)

end LocalGlobal

/-! ### A check that the hypotheses of the induction step can be met -/

section Check

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The all-ones `2 × 2` matrix. -/
def onesTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => (1 : ℝ)

theorem onesTwo_apply (i j : Fin 2) : onesTwo i j = 1 := rfl

theorem onesTwo_transpose : onesTwoᵀ = onesTwo := by
  ext i j; rfl

theorem onesTwo_mulVec (v : Fin 2 → ℝ) (i : Fin 2) : (onesTwo *ᵥ v) i = v 0 + v 1 := by
  simp [onesTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem onesTwo_bform (a : ℝ) (v w : Fin 2 → ℝ) :
    bform (a • onesTwo) v w = a * (v 0 + v 1) * (w 0 + w 1) := by
  simp [bform, onesTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem normalized_onesTwo : normalized onesTwo (fun _ => (1 : ℝ)) = (1 / 2 : ℝ) • onesTwo := by
  ext i j
  rw [normalized_apply, onesTwo_mulVec]
  norm_num [onesTwo_apply]

theorem bform_onesTwo (v w : Fin 2 → ℝ) : bform onesTwo v w = (v 0 + v 1) * (w 0 + w 1) := by
  have h : onesTwo = (1 : ℝ) • onesTwo := by simp
  rw [h, onesTwo_bform, one_mul]

/-- **A check that the hypotheses of the induction step can be met.** For the all-ones matrix with
`h = (1, 1)` and both lower matrices `J / 2`, the inheritance property is `(Jv)_i = v₀ + v₁ =
⟨v, (J/2) h⟩`, the pullback property an equality, and `1 • 1 + normalized J h` has all its entries
positive. The conclusion is the hyperbolicity of `J`. -/
theorem isHyperbolic_onesTwo : IsHyperbolic onesTwo := by
  have h1 : ∀ i, 0 < (onesTwo *ᵥ (fun _ => (1 : ℝ))) i := fun i => by
    rw [onesTwo_mulVec]; norm_num
  have h2 : ∀ i : Fin 2, IsHyperbolic ((1 / 2 : ℝ) • onesTwo) := by
    intro i v w hw
    simp only [onesTwo_bform] at hw ⊢
    nlinarith [sq_nonneg ((w 0 + w 1) * (v 0 + v 1))]
  have h3 : ∀ (v : Fin 2 → ℝ) (i : Fin 2),
      (onesTwo *ᵥ v) i = bform ((1 / 2 : ℝ) • onesTwo) v (fun _ => (1 : ℝ)) := by
    intro v i
    rw [onesTwo_mulVec, onesTwo_bform]; ring
  have h4 : ∀ v : Fin 2 → ℝ,
      bform onesTwo v v ≤ ∑ i : Fin 2, (1 : ℝ) * bform ((1 / 2 : ℝ) • onesTwo) v v := by
    intro v
    rw [bform_onesTwo]
    simp only [onesTwo_bform, one_mul, Fin.sum_univ_two]
    ring_nf
    exact le_refl _
  have hnn : ∀ i j, 0 ≤ ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      normalized onesTwo (fun _ => (1 : ℝ))) i j := by
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, normalized_onesTwo,
      onesTwo_apply]
    split_ifs <;> norm_num
  have h5 : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      normalized onesTwo (fun _ => (1 : ℝ))).IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos hnn).mpr fun i j => ⟨1, by norm_num, by
      simp only [pow_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        normalized_onesTwo, onesTwo_apply]
      split_ifs <;> norm_num⟩
  exact isHyperbolic_of_inh_pull_irreducible onesTwo onesTwo_transpose (fun _ => 1)
    (fun i => by norm_num) h1 _ h2 h3 h4 ⟨1, h5⟩

end Check

end PosetSharedMiddle
