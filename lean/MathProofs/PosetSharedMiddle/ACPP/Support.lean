import MathProofs.PosetSharedMiddle.ACPP.Pyramid

/-!
# The support function of a set

The mixed volume matrices of [CP22, §6.3] are indexed by the facets of a polytope, and the
polytope is described by its *support vector*, whose entries are the values of its support
function in the facet normals ([CP22, §6.2]). This file defines the support function and proves
the properties of [CP22, §6.2] that the induction of [CP22, §6.4–6.5] uses. It is applied to mixed
volumes in `MixedVolumeRecursion.lean` ([CP22, Lemmas 6.3 and 6.8]).

* `support K u = sup_{x ∈ K} ⟨u, x⟩`. The points of the face `F(K, u)` are the points of `K`
  where `⟨u, ·⟩` equals `support K u` (`support_eq_of_mem_normalFace`, and conversely
  `mem_normalFace_iff_support_eq` for compact `K`); the support is attained on a nonempty compact
  set (`exists_support_eq`) and bounds all its points (`le_support`).
* `support K 0 = 0`; `h_{K + p}(u) = h_K(u) + ⟨u, p⟩` for compact nonempty `K`
  (`support_add_singleton`).
* `h_{aK + bL} = a h_K + b h_L` for nonempty compact `K, L` and `a, b > 0`: "support vectors
  convert Minkowski sum into scalar sum" (`support_smul_add_smul`).
* `h_K(u) > 0` for every `u ≠ 0` when `0` is an interior point of `K`
  (`support_pos_of_mem_interior`): "`h_P` is strictly positive if and only if `0` is contained in
  the interior of `P`"; and `h_K ≥ 0` when `0 ∈ K` (`support_nonneg_of_zero_mem`).

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §6.2:
"For a polytope `P ∈ A`, the support vector `h_P` is given by `h_P⟨i⟩ := sup_{x∈P} ⟨u⟨i⟩, x⟩`, the
distance to the origin `0` of the supporting hyperplane of `P` whose normal direction is `u⟨i⟩`.
Note that the polytope `P ∈ A` is uniquely determined by the support vector `h_P`. Note also that
`h_P` is strictly positive if and only if `0` is contained in the interior of `P`. Finally, note
that support vectors convert Minkowski sum into scalar sum, i.e. `h_{aA+bB} = a h_A + b h_B` for
all `a, b ≥ 0`." Of the second note only the direction "if" is proved, and the third is proved for
`a, b > 0`. That the support vector determines the polytope is not formalized.

[SvH22] Y. Shenfeld, R. van Handel, *The extremals of the Alexandrov–Fenchel inequality for convex
polytopes*, arXiv:2011.04059v2, §2.1.1: "`h_K(u) := sup_{y∈K} ⟨y, u⟩`."
-/

namespace PosetSharedMiddle

open Set

open scoped Pointwise

variable {ι : Type*} [Fintype ι]

/-- **The support function** `h_K(u) = sup_{x ∈ K} ⟨u, x⟩` ([SvH22, §2.1.1]). The support vector
`h_P` of [CP22, §6.2] is `(support P (u 1), …, support P (u d))` for the facet normals `u i`. -/
noncomputable def support (K : Set (ι → ℝ)) (u : ι → ℝ) : ℝ := sSup ((fun x => u ⬝ᵥ x) '' K)

/-- The support is the value at any point that maximizes `⟨u, ·⟩` on the set. -/
theorem support_eq_of_isMax {K : Set (ι → ℝ)} {u z : ι → ℝ} (hz : z ∈ K)
    (hmax : ∀ y ∈ K, u ⬝ᵥ y ≤ u ⬝ᵥ z) : support K u = u ⬝ᵥ z := by
  have hz' : u ⬝ᵥ z ∈ (fun x => u ⬝ᵥ x) '' K :=
    (Set.mem_image _ _ _).mpr ⟨z, hz, rfl⟩
  refine le_antisymm (csSup_le ⟨u ⬝ᵥ z, hz'⟩ ?_)
    (le_csSup (bddAbove_def.2 ⟨u ⬝ᵥ z, fun c hc => ?_⟩) hz')
  · rintro c ⟨y, hy, rfl⟩
    exact hmax y hy
  · obtain ⟨y, hy, rfl⟩ := hc
    exact hmax y hy

/-- Every point of a face has the value of the support there. -/
theorem support_eq_of_mem_normalFace {K : Set (ι → ℝ)} {u x : ι → ℝ}
    (hx : x ∈ normalFace K u) : u ⬝ᵥ x = support K u :=
  (support_eq_of_isMax hx.1 hx.2).symm

/-- No point of a compact set exceeds the support in any direction. -/
theorem le_support {K : Set (ι → ℝ)} (hK : IsCompact K) {u : ι → ℝ} {x : ι → ℝ} (hx : x ∈ K) :
    u ⬝ᵥ x ≤ support K u := by
  have hc : Continuous fun y : ι → ℝ => u ⬝ᵥ y := by
    simp only [dotProduct]
    fun_prop
  exact le_csSup ((hK.image hc).bddAbove) ⟨x, hx, rfl⟩

/-- **The points of a face are exactly the points where the support is attained.** For compact
`K`, `F(K, u) = {x ∈ K : ⟨u, x⟩ = h_K(u)}` ([SvH22, (2.2)]). -/
theorem mem_normalFace_iff_support_eq {K : Set (ι → ℝ)} (hK : IsCompact K) (u : ι → ℝ)
    (x : ι → ℝ) : x ∈ normalFace K u ↔ x ∈ K ∧ u ⬝ᵥ x = support K u := by
  rw [normalFace_eq_sSup hK u]
  rfl

/-- A point of a compact set where the support is attained lies in the face. -/
theorem mem_normalFace_of_support_eq {K : Set (ι → ℝ)} (hK : IsCompact K) {u x : ι → ℝ}
    (hx : x ∈ K) (h : u ⬝ᵥ x = support K u) : x ∈ normalFace K u :=
  (mem_normalFace_iff_support_eq hK u x).mpr ⟨hx, h⟩

/-- The support of a nonempty compact set is attained: in a point of the face. -/
theorem exists_support_eq {K : Set (ι → ℝ)} (hK : IsCompact K) (hne : K.Nonempty) (u : ι → ℝ) :
    ∃ x ∈ K, u ⬝ᵥ x = support K u := by
  obtain ⟨x, hx⟩ := normalFace_nonempty hK hne u
  exact ⟨x, hx.1, support_eq_of_mem_normalFace hx⟩

/-- `h_K(0) = 0`. -/
theorem support_zero (K : Set (ι → ℝ)) : support K 0 = 0 := by
  rw [support]
  simp only [zero_dotProduct]
  rcases K.eq_empty_or_nonempty with h | h
  · rw [h, Set.image_empty]
    simp
  · obtain ⟨x, hx⟩ := h
    have himg : (fun _ : ι → ℝ => (0 : ℝ)) '' K = {(0 : ℝ)} := by
      ext c
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, -, rfl⟩
        rfl
      · rintro rfl
        exact ⟨x, hx, rfl⟩
    rw [himg]
    simp

/-- `h_{K + p}(u) = h_K(u) + ⟨u, p⟩` for nonempty compact `K`. -/
theorem support_add_singleton {K : Set (ι → ℝ)} (hKc : IsCompact K) (hne : K.Nonempty)
    (p u : ι → ℝ) : support (K + {p}) u = support K u + u ⬝ᵥ p := by
  obtain ⟨x, hx, hxS⟩ := exists_support_eq hKc hne u
  rw [show support K u + u ⬝ᵥ p = u ⬝ᵥ (x + p) from by rw [dotProduct_add, ← hxS]]
  refine support_eq_of_isMax (u := u) (z := x + p)
    (Set.mem_add.mpr ⟨x, hx, p, Set.mem_singleton p, rfl⟩) ?_
  intro w hw
  simp only [Set.mem_add, Set.mem_singleton_iff] at hw
  obtain ⟨y, hy, q, hq, rfl⟩ := hw
  rw [hq]
  simp only [dotProduct_add]
  rw [hxS]
  exact add_le_add (le_support hKc hy) le_rfl

/-- `0 ≤ h_K` when `0 ∈ K`. -/
theorem support_nonneg_of_zero_mem {K : Set (ι → ℝ)} (h0 : (0 : ι → ℝ) ∈ K) (u : ι → ℝ) :
    0 ≤ support K u := by
  by_cases hbdd : BddAbove ((fun x => u ⬝ᵥ x) '' K)
  · have : u ⬝ᵥ (0 : ι → ℝ) ≤ support K u := le_csSup hbdd ⟨0, h0, rfl⟩
    simpa only [dotProduct_zero] using this
  · rw [support, csSup_of_not_bddAbove hbdd]
    simp

/-- **Support vectors convert Minkowski sum into scalar sum** ([CP22, §6.2]): for nonempty
compact `K, L` and `a, b > 0`, `h_{aK + bL}(u) = a h_K(u) + b h_L(u)`. -/
theorem support_smul_add_smul {K L : Set (ι → ℝ)} (hKc : IsCompact K) (hK : K.Nonempty)
    (hLc : IsCompact L) (hL : L.Nonempty) (u : ι → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    support (a • K + b • L) u = a * support K u + b * support L u := by
  obtain ⟨x, hx, hxS⟩ := exists_support_eq hKc hK u
  obtain ⟨y, hy, hyS⟩ := exists_support_eq hLc hL u
  have hmem : a • x + b • y ∈ normalFace (a • K + b • L) u := by
    rw [normalFace_smul_add_smul K L u ha hb]
    exact add_mem_add
      (⟨x, mem_normalFace_of_support_eq hKc hx hxS, rfl⟩ : a • x ∈ a • normalFace K u)
      (⟨y, mem_normalFace_of_support_eq hLc hy hyS, rfl⟩ : b • y ∈ b • normalFace L u)
  rw [← support_eq_of_mem_normalFace hmem]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hxS, hyS]

/-- **If `0` is an interior point of a compact set `K`, the support is strictly positive in every
nonzero direction**: "`h_P` is strictly positive if and only if `0` is contained in the interior
of `P`" ([CP22, §6.2]), the direction that is used in [CP22]. -/
theorem support_pos_of_mem_interior {K : Set (ι → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (h0 : (0 : ι → ℝ) ∈ interior K) {u : ι → ℝ} (hu : u ≠ 0) : 0 < support K u := by
  obtain ⟨x, hx⟩ := normalFace_nonempty hK hne u
  rw [← support_eq_of_mem_normalFace hx]
  exact dotProduct_pos_of_mem_normalFace h0 hu hx

end PosetSharedMiddle
