import MathProofs.PosetSharedMiddle.ACPP.PolytopeFace
import MathProofs.PosetSharedMiddle.ACPP.Cavalieri
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A convex body as the union of the pyramids over its faces

For a set `F`, `pyramid F` is the pyramid with apex `0` and base `F`, the points `t x` with
`0 ≤ t ≤ 1` and `x ∈ F` (for convex `F`, `conv(F ∪ {0})`).

Let `K ⊂ ℝⁿ` (`n ≥ 1`) be compact and convex with `0` in its interior. This file proves the
decomposition of [CP22, proof of Lemma 6.7] of `K` into the pyramids `conv(F ∪ {0})` over its
faces, and computes the volume of a pyramid by slicing.

* `exists_mem_pyramid_normalFace`: every `x ∈ K` lies in the pyramid over a face `F(K, u)`,
  `u ≠ 0`. For `x ≠ 0`, `y = x / gauge_K(x)` is a boundary point of `K`, and a supporting
  hyperplane at `y` (`geometric_hahn_banach_open_point`) gives `u` with `y ∈ F(K, u)`.
* `aedisjoint_pyramid_normalFace`: the pyramids over two different faces `F(K, u) ≠ F(K, v)`
  meet in a set of volume zero, which lies in the hyperplane `⟨h_K(v) u − h_K(u) v, x⟩ = 0`.
* `volume_eq_sum_volume_pyramid`: so if `U` is a finite set of nonzero directions with one
  direction for each face `F(K, u)`, `u ≠ 0`, then `vol(K) = ∑_{u ∈ U} vol(pyramid F(K, u))`.
* `volume_pyramid`: if `F ⊂ ℝᵐ⁺¹` is compact and lies in the hyperplane `⟨u, x⟩ = c` with
  `c > 0`, and `u_j ≠ 0`, then
  `vol(pyramid F) = κ c vol_m(π_j F)`, where `π_j` deletes the coordinate `j`
  (`Fin.removeNth j`) and `κ = pyramidConst u j > 0` depends only on `u` and `j`. The linear map
  `T x = (⟨u, x⟩, π_j x)` (`pyramidMap`) is invertible, the slice of `T(pyramid F)` at height
  `s ∈ [0, c]` is `(s / c) π_j F`, and Cavalieri's principle (`Cavalieri.lean`) gives
  `vol(T(pyramid F)) = ∫₀^c (s / c)ᵐ ds · vol_m(π_j F) = c / (m + 1) · vol_m(π_j F)`.

## Source

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §6.2,
from the proof of Lemma 6.7 (`Vol_m(P) = (1/m) ∑_i h_P⟨i⟩ Vol_{m−1}(F⟨i⟩)`): "we may assume that
the origin 0 is contained in the interior of P. Then P is the union of the pyramids
conv(F⟨i⟩ ∪ {0}), 1 ≤ i ≤ d, which have disjoint interiors. This implies the equation (6.5)."

Here the faces `F(K, u)` of every dimension are used, not only the facets: the pyramid over a
face of dimension at most `n − 2` has volume zero, and `volume_pyramid` holds for every face. The
`(m − 1)`-dimensional volume of a facet in (6.5) is replaced by the volume of its projection
`π_j F`, which differs from it by a factor depending only on `u` and `j`; the constant
`pyramidConst u j` absorbs that factor.
-/

namespace PosetSharedMiddle

open MeasureTheory Set
open scoped Pointwise ENNReal

section Pyramid

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The pyramid with apex `0` and base `F`: the points `t x` with `0 ≤ t ≤ 1` and `x ∈ F`. For
convex `F` this is `conv(F ∪ {0})`. -/
def pyramid (F : Set E) : Set E :=
  Icc (0 : ℝ) 1 • F

/-- A pyramid with apex `0` over a subset of a convex set containing `0` lies in that set. -/
theorem pyramid_subset {K F : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) (hF : F ⊆ K) :
    pyramid F ⊆ K := by
  rintro _ ⟨t, ht, f, hf, rfl⟩
  exact hK.smul_mem_of_zero_mem h0 (hF hf) ht

end Pyramid

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- A pyramid over a compact base is compact. -/
theorem isCompact_pyramid {F : Set (ι → ℝ)} (hF : IsCompact F) : IsCompact (pyramid F) :=
  isCompact_Icc.smul_set hF

/-- If `0` is an interior point of `K` and `u ≠ 0`, then `⟨u, f⟩ > 0` on the face `F(K, u)`:
`K` contains `t u` for some `t > 0`, and `⟨u, t u⟩ > 0`. -/
theorem dotProduct_pos_of_mem_normalFace {K : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∈ interior K)
    {u f : ι → ℝ} (hu : u ≠ 0) (hf : f ∈ normalFace K u) : 0 < u ⬝ᵥ f := by
  have hK : K ∈ nhds (0 : ι → ℝ) := mem_interior_iff_mem_nhds.mp h0
  have hc : Continuous fun t : ℝ => t • u := continuous_id.smul continuous_const
  have hev : ∀ᶠ t in nhds (0 : ℝ), t • u ∈ K :=
    hc.continuousAt.preimage_mem_nhds (by rwa [zero_smul])
  have hev' : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), t • u ∈ K ∧ t ∈ Ioi 0 :=
    (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, ht, htpos⟩ := hev'.exists
  have h := hf.2 _ ht
  rw [dotProduct_smul, smul_eq_mul] at h
  have huu : 0 < u ⬝ᵥ u :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
      (fun h0' => hu (dotProduct_self_eq_zero.mp h0'.symm))
  exact lt_of_lt_of_le (mul_pos (mem_Ioi.mp htpos) huu) h

/-- **Pyramids over different faces are almost disjoint.** Let `K` be compact with `0` in its
interior, `u, v ≠ 0`, and `F(K, u) ≠ F(K, v)`. With `α = h_K(u) > 0` and `β = h_K(v) > 0`, a
common point `x = s f = s' g` (`f ∈ F(K, u)`, `g ∈ F(K, v)`, `s, s' ∈ [0, 1]`) has `s = s'`,
so `⟨u, x⟩ = s α` and `⟨v, x⟩ = s β`: it lies in the hyperplane `⟨β u − α v, x⟩ = 0`. That
hyperplane is proper (`β u = α v` would give `F(K, u) = F(K, v)`), so it has volume zero. -/
theorem aedisjoint_pyramid_normalFace {K : Set (ι → ℝ)} (hK : IsCompact K)
    (h0 : (0 : ι → ℝ) ∈ interior K) {u v : ι → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : normalFace K u ≠ normalFace K v) :
    AEDisjoint volume (pyramid (normalFace K u)) (pyramid (normalFace K v)) := by
  have hne : K.Nonempty := ⟨0, interior_subset h0⟩
  obtain ⟨f₀, hf₀⟩ := normalFace_nonempty hK hne u
  obtain ⟨g₀, hg₀⟩ := normalFace_nonempty hK hne v
  have hα : 0 < u ⬝ᵥ f₀ := dotProduct_pos_of_mem_normalFace h0 hu hf₀
  have hβ : 0 < v ⬝ᵥ g₀ := dotProduct_pos_of_mem_normalFace h0 hv hg₀
  set α := u ⬝ᵥ f₀ with hα_def
  set β := v ⬝ᵥ g₀ with hβ_def
  set w : ι → ℝ := β • u - α • v with hw_def
  have hw : w ≠ 0 := by
    intro hw0
    apply huv
    have h1 : β • u = α • v := sub_eq_zero.mp hw0
    have hvu : v = (β / α) • u := by
      rw [div_eq_inv_mul, mul_smul, h1, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    rw [hvu, normalFace_smul K u (div_pos hβ hα)]
  let φ : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => w ⬝ᵥ x
      map_add' := dotProduct_add w
      map_smul' := fun r x => dotProduct_smul r w x }
  have hker : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have hmem : w ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    exact hw (dotProduct_self_eq_zero.mp (LinearMap.mem_ker.mp hmem))
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ hker)
  rintro x ⟨⟨s, hs, f, hf, rfl⟩, ⟨s', hs', g, hg, hgx⟩⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  change w ⬝ᵥ (s • f) = 0
  change s' • g = s • f at hgx
  have hfα : u ⬝ᵥ f = α := le_antisymm (hf₀.2 f hf.1) (hf.2 f₀ hf₀.1)
  have hgβ : v ⬝ᵥ g = β := le_antisymm (hg₀.2 g hg.1) (hg.2 g₀ hg₀.1)
  have hug : u ⬝ᵥ g ≤ α := hf₀.2 g hg.1
  have hvf : v ⬝ᵥ f ≤ β := hg₀.2 f hf.1
  have e1 : s' * (u ⬝ᵥ g) = s * α := by
    have h := congrArg (fun x => u ⬝ᵥ x) hgx
    simp only [dotProduct_smul, smul_eq_mul, hfα] at h
    exact h
  have e2 : s' * β = s * (v ⬝ᵥ f) := by
    have h := congrArg (fun x => v ⬝ᵥ x) hgx
    simp only [dotProduct_smul, smul_eq_mul, hgβ] at h
    exact h
  have hss : s = s' := by
    have h1 : s * α ≤ s' * α := by rw [← e1]; exact mul_le_mul_of_nonneg_left hug hs'.1
    have h2 : s' * β ≤ s * β := by rw [e2]; exact mul_le_mul_of_nonneg_left hvf hs.1
    exact le_antisymm (le_of_mul_le_mul_right h1 hα) (le_of_mul_le_mul_right h2 hβ)
  subst hss
  have e3 : v ⬝ᵥ (s • f) = s * β := by
    rw [← hgx, dotProduct_smul, smul_eq_mul, hgβ]
  rw [hw_def, sub_dotProduct, smul_dotProduct, smul_dotProduct, e3, dotProduct_smul, hfα]
  simp only [smul_eq_mul]
  ring

/-- **Every point of `K` lies in the pyramid over a face of `K`.** Let `K` be compact and convex
with `0` in its interior. For `x ≠ 0` in `K`, `g = gauge_K(x) ∈ (0, 1]`, the point `y = x / g`
lies on the boundary of `K` (`gauge_eq_one_iff_mem_frontier`), a linear form separating `y` from
the interior of `K` (`geometric_hahn_banach_open_point`) is `⟨u, ·⟩` with `u ≠ 0` and
`y ∈ F(K, u)`, and `x = g y`. The point `0` lies in every pyramid. -/
theorem exists_mem_pyramid_normalFace [Nonempty ι] {K : Set (ι → ℝ)} (hK : IsCompact K)
    (hKc : Convex ℝ K) (h0 : (0 : ι → ℝ) ∈ interior K) {x : ι → ℝ} (hx : x ∈ K) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ x ∈ pyramid (normalFace K u) := by
  classical
  have hK0 : K ∈ nhds (0 : ι → ℝ) := mem_interior_iff_mem_nhds.mp h0
  rcases eq_or_ne x 0 with rfl | hx0
  · refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Classical.arbitrary ι)), ?_⟩
    obtain ⟨f, hf⟩ := normalFace_nonempty hK ⟨0, interior_subset h0⟩ (fun _ : ι => (1 : ℝ))
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, f, hf, zero_smul ℝ f⟩
  set g := gauge K x with hg_def
  have hg : 0 < g := (gauge_pos (absorbent_nhds_zero hK0) (hK.isVonNBounded ℝ)).mpr hx0
  have hg1 : g ≤ 1 := gauge_le_one_of_mem hx
  set y := g⁻¹ • x with hy_def
  have hgy : gauge K y = 1 := by
    rw [hy_def, gauge_smul_of_nonneg (inv_nonneg.mpr hg.le), smul_eq_mul, ← hg_def,
      inv_mul_cancel₀ hg.ne']
  have hyfr : y ∈ frontier K := (gauge_eq_one_iff_mem_frontier hKc hK0).mp hgy
  have hyK : y ∈ K := hK.isClosed.frontier_subset hyfr
  have hyint : y ∉ interior K := hyfr.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hKc.interior isOpen_interior hyint
  have hle : ∀ z ∈ K, f z ≤ f y := by
    have hcl : closure (interior K) ⊆ {z | f z ≤ f y} :=
      closure_minimal (fun z hz => (hf z hz).le) (isClosed_le f.continuous continuous_const)
    intro z hz
    have hz' : z ∈ closure (interior K) := by
      rw [hKc.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0⟩]
      exact subset_closure hz
    exact hcl hz'
  set u : ι → ℝ := fun i => f (Pi.single i 1) with hu_def
  have hfu : ∀ z, f z = u ⬝ᵥ z := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    simp only [dotProduct, hu_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (z i) : ι → ℝ) = z i • Pi.single i (1 : ℝ) by
      ext k
      by_cases h : k = i
      · subst h; simp
      · simp [h]]
    rw [map_smul, smul_eq_mul, mul_comm]
  have hu : u ≠ 0 := by
    intro hu0
    have h := hf 0 h0
    rw [hfu, hfu, hu0, zero_dotProduct, zero_dotProduct] at h
    exact lt_irrefl _ h
  refine ⟨u, hu, g, ⟨hg.le, hg1⟩, y, ⟨hyK, fun z hz => ?_⟩, ?_⟩
  · rw [← hfu, ← hfu]
    exact hle z hz
  · show g • (g⁻¹ • x) = x
    exact smul_inv_smul₀ hg.ne' x

/-- **A convex body is the almost disjoint union of the pyramids over its faces** ([CP22, proof
of Lemma 6.7]). Let `K` be compact and convex with `0` in its interior, and let `U` be a finite
set of nonzero directions such that every face `F(K, v)`, `v ≠ 0`, is `F(K, u)` for exactly one
`u ∈ U`. Then `vol(K) = ∑_{u ∈ U} vol(pyramid F(K, u))`. -/
theorem volume_eq_sum_volume_pyramid [Nonempty ι] {K : Set (ι → ℝ)} (hK : IsCompact K)
    (hKc : Convex ℝ K) (h0 : (0 : ι → ℝ) ∈ interior K) (U : Finset (ι → ℝ))
    (hU : ∀ u ∈ U, u ≠ 0)
    (hcov : ∀ v : ι → ℝ, v ≠ 0 → ∃ u ∈ U, normalFace K v = normalFace K u)
    (hinj : Set.InjOn (normalFace K) U) :
    volume K = ∑ u ∈ U, volume (pyramid (normalFace K u)) := by
  have hKeq : K = ⋃ u ∈ U, pyramid (normalFace K u) := by
    refine Subset.antisymm (fun x hx => ?_)
      (iUnion₂_subset fun u _ =>
        pyramid_subset hKc (interior_subset h0) (normalFace_subset K u))
    obtain ⟨v, hv, hxv⟩ := exists_mem_pyramid_normalFace hK hKc h0 hx
    obtain ⟨u, hu, huv⟩ := hcov v hv
    rw [huv] at hxv
    exact mem_iUnion₂.mpr ⟨u, hu, hxv⟩
  conv_lhs => rw [hKeq]
  refine measure_biUnion_finset₀ (fun u hu u' hu' hne => ?_) (fun u _ => ?_)
  · exact aedisjoint_pyramid_normalFace hK h0 (hU u (Finset.mem_coe.mp hu))
      (hU u' (Finset.mem_coe.mp hu')) fun h => hne (hinj hu hu' h)
  · exact (isCompact_pyramid (isCompact_normalFace hK u)).measurableSet.nullMeasurableSet

section Volume

variable {m : ℕ}

/-- The linear map `x ↦ (⟨u, x⟩, π_j x)` of `ℝᵐ⁺¹`, where `π_j x = Fin.removeNth j x` deletes
the coordinate `j`. -/
def pyramidMap (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun x := Fin.cons (u ⬝ᵥ x) (Fin.removeNth j x)
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [dotProduct_add, Fin.removeNth]
  map_smul' r x := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [dotProduct_smul, Fin.removeNth]

theorem pyramidMap_apply (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    pyramidMap u j x = Fin.cons (u ⬝ᵥ x) (Fin.removeNth j x) :=
  rfl

/-- `pyramidMap u j` is invertible when `u_j ≠ 0`. -/
theorem det_pyramidMap_ne_zero {u : Fin (m + 1) → ℝ} {j : Fin (m + 1)} (hj : u j ≠ 0) :
    LinearMap.det (pyramidMap u j) ≠ 0 := by
  have hunit : IsUnit (pyramidMap u j) := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hcons : (Fin.cons (u ⬝ᵥ x) (Fin.removeNth j x) : Fin (m + 1) → ℝ) =
        Fin.cons (0 : ℝ) (0 : Fin m → ℝ) := by
      rw [← pyramidMap_apply, hx]
      ext i
      refine Fin.cases ?_ (fun k => ?_) i <;> simp
    obtain ⟨h1, h2⟩ := Fin.cons_inj.mp hcons
    have hoff : ∀ k, x (j.succAbove k) = 0 := fun k => congrFun h2 k
    have hxj : x = Pi.single j (x j) := by
      ext i
      rcases eq_or_ne i j with rfl | hij
      · simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        simp [hoff k, Fin.succAbove_ne j k]
    rw [hxj, dotProduct_single] at h1
    have hxj0 : x j = 0 := (mul_eq_zero.mp h1).resolve_left hj
    rw [hxj, hxj0, Pi.single_zero]
  exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- The constant `κ = 1 / ((m + 1) |det T|)` of `volume_pyramid`, `T = pyramidMap u j`. -/
noncomputable def pyramidConst (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℝ :=
  ((m + 1 : ℝ) * |LinearMap.det (pyramidMap u j)|)⁻¹

theorem pyramidConst_pos {u : Fin (m + 1) → ℝ} {j : Fin (m + 1)} (hj : u j ≠ 0) :
    0 < pyramidConst u j :=
  inv_pos.mpr (mul_pos (by positivity) (abs_pos.mpr (det_pyramidMap_ne_zero hj)))

/-- **The volume of a pyramid** (the volume of a pyramid is `1/(m + 1)` times height times the
area of its base). If `F ⊂ ℝᵐ⁺¹` is compact and lies in the hyperplane `⟨u, x⟩ = c` with
`c > 0`, and `u_j ≠ 0`, then `vol(pyramid F) = κ c vol_m(π_j F)` with
`κ = pyramidConst u j`. -/
theorem volume_pyramid {u : Fin (m + 1) → ℝ} {j : Fin (m + 1)} (hj : u j ≠ 0)
    {F : Set (Fin (m + 1) → ℝ)} (hF : IsCompact F) {c : ℝ} (hc : 0 < c)
    (hFc : ∀ x ∈ F, u ⬝ᵥ x = c) :
    volume (pyramid F) =
      ENNReal.ofReal (pyramidConst u j * c) * volume (Fin.removeNth j '' F) := by
  set T := pyramidMap u j with hT_def
  set G := Fin.removeNth j '' F with hG_def
  have hTcons : ∀ (t : ℝ) (f : Fin (m + 1) → ℝ), f ∈ F →
      T (t • f) = Fin.cons (t * c) (t • Fin.removeNth j f) := by
    intro t f hf
    rw [map_smul, hT_def, pyramidMap_apply, hFc f hf]
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  -- the slices of `T (pyramid F)` at the heights `s ∈ [0, c]` are `(s / c) G`, the others empty
  have hslice_in : ∀ s ∈ Icc 0 c,
      {y : Fin m → ℝ | (Fin.cons s y : Fin (m + 1) → ℝ) ∈ T '' pyramid F} = (s / c) • G := by
    intro s hs
    ext y
    constructor
    · rintro ⟨_, ⟨t, -, f, hf, rfl⟩, hTx⟩
      rw [hTcons t f hf] at hTx
      obtain ⟨hts, hty⟩ := Fin.cons_inj.mp hTx
      refine ⟨Fin.removeNth j f, ⟨f, hf, rfl⟩, ?_⟩
      rw [← hty, ← hts, mul_div_cancel_right₀ t hc.ne']
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨(s / c) • f,
        ⟨s / c, ⟨div_nonneg hs.1 hc.le, div_le_one_of_le₀ hs.2 hc.le⟩, f, hf, rfl⟩, ?_⟩
      rw [hTcons (s / c) f hf, div_mul_cancel₀ s hc.ne']
  have hslice_out : ∀ s ∉ Icc 0 c,
      {y : Fin m → ℝ | (Fin.cons s y : Fin (m + 1) → ℝ) ∈ T '' pyramid F} = ∅ := by
    intro s hs
    refine eq_empty_of_forall_notMem fun y hy => hs ?_
    obtain ⟨_, ⟨t, ht, f, hf, rfl⟩, hTx⟩ := hy
    rw [hTcons t f hf] at hTx
    obtain ⟨hts, -⟩ := Fin.cons_inj.mp hTx
    rw [← hts]
    exact ⟨mul_nonneg ht.1 hc.le, mul_le_of_le_one_left hc.le ht.2⟩
  have hTmeas : MeasurableSet (T '' pyramid F) :=
    ((isCompact_pyramid hF).image T.continuous_of_finiteDimensional).measurableSet
  have hcont : Continuous fun s : ℝ => (s / c) ^ m := (continuous_id.div_const c).pow m
  -- `vol(T (pyramid F)) = c / (m + 1) · vol(G)`
  have hvolT : volume (T '' pyramid F) = ENNReal.ofReal (c / (m + 1)) * volume G := by
    rw [volume_eq_lintegral_volume_slice hTmeas]
    have hs : ∀ s, volume {y : Fin m → ℝ | (Fin.cons s y : Fin (m + 1) → ℝ) ∈ T '' pyramid F} =
        (Icc 0 c).indicator (fun s => ENNReal.ofReal ((s / c) ^ m) * volume G) s := by
      intro s
      by_cases hs : s ∈ Icc 0 c
      · rw [hslice_in s hs, indicator_of_mem hs, Measure.addHaar_smul, Module.finrank_fin_fun,
          abs_of_nonneg (pow_nonneg (div_nonneg hs.1 hc.le) m)]
      · rw [hslice_out s hs, indicator_of_notMem hs, measure_empty]
    rw [lintegral_congr hs, lintegral_indicator measurableSet_Icc,
      lintegral_mul_const _ hcont.measurable.ennreal_ofReal]
    congr 1
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs =>
        pow_nonneg (div_nonneg hs.1 hc.le) m)]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc.le]
    simp_rw [div_pow]
    rw [intervalIntegral.integral_div, integral_pow]
    field_simp
    ring
  have himage := Measure.addHaar_image_linearMap volume T (pyramid F)
  rw [hvolT] at himage
  have hdet : 0 < |LinearMap.det T| := abs_pos.mpr (det_pyramidMap_ne_zero hj)
  calc volume (pyramid F)
      = ENNReal.ofReal (|LinearMap.det T|⁻¹) *
          (ENNReal.ofReal |LinearMap.det T| * volume (pyramid F)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hdet.le),
          inv_mul_cancel₀ hdet.ne', ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (|LinearMap.det T|⁻¹) * (ENNReal.ofReal (c / (m + 1)) * volume G) := by
        rw [himage]
    _ = ENNReal.ofReal (pyramidConst u j * c) * volume G := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hdet.le)]
        congr 2
        rw [pyramidConst, ← hT_def]
        field_simp

end Volume

end PosetSharedMiddle
