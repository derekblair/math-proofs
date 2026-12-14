import MathProofs.PosetSharedMiddle.ACPP.StronglyIsomorphic
import MathProofs.PosetSharedMiddle.ACPP.SliceVolume
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The slices of the order polytope are strongly isomorphic polytopes

For incomparable `x`, `y` and `0 < c < 1`, the slice `S_c = orderSlice hxy c`
(`OrderSlice.lean`) is a polytope with nonempty interior, and any two such slices are strongly
isomorphic:

* `orderSlice_eq_convexHull`: `S_0` and `S_1` are the convex hulls of their points with
  coordinates in `{0, 1}`. A point of `S_0` or `S_1` with a coordinate `v ∈ (0, 1)` is the
  midpoint of two points of the slice: move all coordinates equal to `v` up and down by a small
  `δ` (`exists_levelShift_mem`). So it is not an extreme point, and the Krein–Milman theorem
  (`closure_convexHull_extremePoints`) gives the claim.
* `isPolytope_orderSlice`: `S_c = (1 - c) S_0 + c S_1` (`orderSlice_minkowski`) is then a
  polytope.
* `interior_orderSlice_nonempty`: `S_c` has positive volume (`volume_orderSlice`), so it is not
  contained in a hyperplane, and a convex set that is not has nonempty interior.
* `stronglyIsomorphic_orderSlice`: `S_c` and `S_{c'}` are strongly isomorphic, by [CP22,
  Lemma 6.18] (`stronglyIsomorphic_smul_add_smul`) applied to `S_0` and `S_1`.
* `smul_orderSlice_add_smul`: `a S_c + b S_{c'} = (a + b) S_{c''}` with
  `c'' = (a c + b c') / (a + b)`, for `a, b > 0`.
-/

namespace PosetSharedMiddle

open MeasureTheory Set Finset
open scoped Pointwise

section Level

variable {β : Type*} [PartialOrder β] [Fintype β]

/-- **Moving a level set**: if `t ∈ O_P` and `0 < v < 1`, there is `δ > 0` such that
`t + σ 1_{t = v}` lies in `O_P` for every `|σ| ≤ δ`. -/
theorem exists_levelShift_mem {t : β → ℝ} (ht : t ∈ orderPolytope β) {v : ℝ} (hv0 : 0 < v)
    (hv1 : v < 1) : ∃ δ > 0, ∀ σ : ℝ, |σ| ≤ δ →
      (fun z => t z + σ * (if t z = v then 1 else 0)) ∈ orderPolytope β := by
  classical
  let g : β → ℝ := fun z => if t z = v then 1 else |t z - v|
  let D : Finset ℝ := insert v (insert (1 - v) (univ.image g))
  have hD : D.Nonempty := ⟨v, mem_insert_self _ _⟩
  refine ⟨D.min' hD, ?_, fun σ hσ => ?_⟩
  · refine (Finset.lt_min'_iff D hD).mpr fun r hr => ?_
    have hr' : r ∈ insert v (insert (1 - v) (Finset.image g Finset.univ)) := hr
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hr'
    rcases hr' with rfl | rfl | ⟨z, rfl⟩
    · exact hv0
    · linarith
    · by_cases h : t z = v
      · simp [g, h]
      · simp only [g, h]
        exact abs_pos.mpr (sub_ne_zero.mpr h)
  have hv : D.min' hD ≤ v := min'_le _ _ (mem_insert_self _ _)
  have h1v : D.min' hD ≤ 1 - v := min'_le _ _ (mem_insert_of_mem (mem_insert_self _ _))
  have hg : ∀ z, t z ≠ v → D.min' hD ≤ |t z - v| := fun z hz => by
    have h := min'_le D (g z)
      (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem g (mem_univ z))))
    simpa [g, hz] using h
  obtain ⟨hσl, hσr⟩ := abs_le.mp hσ
  refine ⟨fun z w hzw => ?_, fun z => ?_⟩
  · have hle := ht.1 z w hzw
    by_cases hz : t z = v <;> by_cases hw : t w = v
    · simp [hz, hw]
    · have hlt : v < t w := lt_of_le_of_ne (hz ▸ hle) (Ne.symm hw)
      have := hg w hw
      rw [abs_of_pos (sub_pos.mpr hlt)] at this
      simp only [hz, hw]
      simp only [ite_true, ite_false]
      linarith
    · have hlt : t z < v := lt_of_le_of_ne (hw ▸ hle) hz
      have := hg z hz
      rw [abs_of_neg (sub_neg.mpr hlt)] at this
      simp only [hz, hw]
      simp only [ite_true, ite_false]
      linarith
    · simp only [hz, hw]
      simp only [ite_false]
      linarith
  · by_cases hz : t z = v
    · simp only [hz]
      simp only [ite_true]
      constructor <;> linarith
    · simp only [hz]
      simp only [ite_false, mul_zero, add_zero]
      exact ht.2 z

end Level

/-- The points of `ℝ^ι` with all coordinates in `{0, 1}`. -/
def zeroOneSet (ι : Type*) : Set (ι → ℝ) :=
  {s | ∀ z, s z = 0 ∨ s z = 1}

/-- There are finitely many such points. -/
theorem zeroOneSet_finite (ι : Type*) [Finite ι] : (zeroOneSet ι).Finite := by
  have h : zeroOneSet ι = Set.pi univ fun _ => ({0, 1} : Set ℝ) := by
    ext s
    simp [zeroOneSet, Set.mem_pi]
  rw [h]
  exact Set.Finite.pi fun _ => Set.toFinite _

section Slice

variable {β : Type*} [PartialOrder β] [Fintype β] [DecidableEq β] {x y : β}

/-- For `c = 0` or `c = 1`, an extreme point of `orderSlice hxy c` has all coordinates in
`{0, 1}`: a point with a coordinate `v ∈ (0, 1)` is the midpoint of two points of the slice. -/
theorem mem_zeroOneSet_of_mem_extremePoints (hxy : x ≠ y) {c : ℝ} (hc : c = 0 ∨ c = 1)
    {s : {z // z ≠ y} → ℝ} (hs : s ∈ (orderSlice hxy c).extremePoints ℝ) :
    s ∈ zeroOneSet {z // z ≠ y} := by
  classical
  by_contra hne
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, ¬ (s z₀ = 0 ∨ s z₀ = 1) := not_forall.mp hne
  obtain ⟨hsS, hsext⟩ := mem_extremePoints_iff_left.mp hs
  have ht : sliceExt hxy c s ∈ orderPolytope β := hsS
  have hv01 : s z₀ ∈ Icc (0 : ℝ) 1 := by
    have h := ht.2 z₀
    rwa [sliceExt_coe] at h
  have hv0 : 0 < s z₀ := lt_of_le_of_ne hv01.1 fun h => hz₀ (Or.inl h.symm)
  have hv1 : s z₀ < 1 := lt_of_le_of_ne hv01.2 fun h => hz₀ (Or.inr h)
  obtain ⟨δ, hδ, hshift⟩ := exists_levelShift_mem ht hv0 hv1
  let d : {z // z ≠ y} → ℝ := fun z => if s z = s z₀ then 1 else 0
  have hext : ∀ σ : ℝ, sliceExt hxy c (s + σ • d) =
      fun z => sliceExt hxy c s z + σ * (if sliceExt hxy c s z = s z₀ then 1 else 0) := by
    intro σ
    funext z
    by_cases hz : z = y
    · subst hz
      simp only [sliceExt_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d]
      rcases hc with rfl | rfl
      · simp only [add_zero]
      · have hx0 : s ⟨x, hxy⟩ = 0 := by
          have h1 := (ht.2 x).1
          have h2 := (ht.2 z).2
          rw [sliceExt_of_ne hxy _ _ hxy] at h1
          rw [sliceExt_self] at h2
          linarith
        have h1 : ¬ (0 : ℝ) = s z₀ := hv0.ne
        have h2 : ¬ (0 : ℝ) + 1 = s z₀ := by
          rw [zero_add]
          exact hv1.ne'
        simp only [hx0, h1, h2]
        simp only [ite_false]
        ring
    · simp only [sliceExt_of_ne hxy _ _ hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d]
  have hmem : ∀ σ : ℝ, |σ| ≤ δ → s + σ • d ∈ orderSlice hxy c := fun σ hσ => by
    show sliceExt hxy c (s + σ • d) ∈ orderPolytope β
    rw [hext]
    exact hshift σ hσ
  have hmid : s ∈ openSegment ℝ (s + δ • d) (s + (-δ) • d) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring⟩
  have heq := hsext _ (hmem δ (by rw [abs_of_pos hδ])) _
    (hmem (-δ) (by rw [abs_neg, abs_of_pos hδ])) hmid
  have hz := congrFun heq z₀
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d] at hz
  simp only [ite_true] at hz
  linarith

/-- For `c = 0` or `c = 1`, `orderSlice hxy c` is the convex hull of its points with coordinates
in `{0, 1}` (Krein–Milman). -/
theorem orderSlice_eq_convexHull (hxy : x ≠ y) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    orderSlice hxy c = convexHull ℝ (orderSlice hxy c ∩ zeroOneSet {z // z ≠ y}) := by
  have hfin : (orderSlice hxy c ∩ zeroOneSet {z // z ≠ y}).Finite :=
    (zeroOneSet_finite _).subset inter_subset_right
  apply subset_antisymm
  · calc orderSlice hxy c = closure (convexHull ℝ ((orderSlice hxy c).extremePoints ℝ)) :=
          (closure_convexHull_extremePoints (isCompact_orderSlice hxy c)
            (convex_orderSlice hxy c)).symm
      _ ⊆ closure (convexHull ℝ (orderSlice hxy c ∩ zeroOneSet {z // z ≠ y})) :=
          closure_mono (convexHull_mono fun s hs =>
            ⟨extremePoints_subset hs, mem_zeroOneSet_of_mem_extremePoints hxy hc hs⟩)
      _ = convexHull ℝ (orderSlice hxy c ∩ zeroOneSet {z // z ≠ y}) :=
          (Set.Finite.isCompact_convexHull ℝ hfin).isClosed.closure_eq
  · exact convexHull_min inter_subset_left (convex_orderSlice hxy c)

/-- **The slices are polytopes**: `orderSlice hxy c` is a polytope for `0 < c < 1`
(`y ≰ x`, so that `S_1` is nonempty). -/
theorem isPolytope_orderSlice (hxy : x ≠ y) (hyx : ¬ y ≤ x) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    IsPolytope (orderSlice hxy c) := by
  classical
  have h0 : IsPolytope (orderSlice hxy 0) :=
    ⟨_, (zeroOneSet_finite _).subset inter_subset_right,
      ⟨0, zero_mem_orderSlice_zero hxy, fun _ => Or.inl rfl⟩,
      orderSlice_eq_convexHull hxy (Or.inl rfl)⟩
  have h1 : IsPolytope (orderSlice hxy 1) :=
    ⟨_, (zeroOneSet_finite _).subset inter_subset_right,
      ⟨upperIndicator y, upperIndicator_mem_orderSlice_one hxy hyx, fun z => by
        unfold upperIndicator
        by_cases h : y ≤ z.1
        · simp [h]
        · simp [h]⟩,
      orderSlice_eq_convexHull hxy (Or.inr rfl)⟩
  rw [← orderSlice_minkowski hxy hc0 hc1]
  exact h0.smul_add_smul h1 _ _

/-- **The slices have nonempty interior**: for incomparable `x`, `y` and `0 < c < 1`, the
volume of `orderSlice hxy c` is positive (`volume_orderSlice`), so it does not lie in a proper
affine subspace. -/
theorem interior_orderSlice_nonempty (hxy : Incomp x y) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (interior (orderSlice hxy.ne c)).Nonempty := by
  rw [(convex_orderSlice hxy.ne c).interior_nonempty_iff_affineSpan_eq_top]
  by_contra htop
  have h0 : volume (orderSlice hxy.ne c) = 0 :=
    measure_mono_null (subset_affineSpan ℝ _) (Measure.addHaar_affineSubspace volume _ htop)
  rw [volume_orderSlice hxy.ne hc0 hc1, ENNReal.ofReal_eq_zero] at h0
  have hn : 1 < Fintype.card β := Fintype.one_lt_card_iff.mpr ⟨x, y, hxy.ne⟩
  have h1c : 0 < 1 - c := by linarith
  have hterm : 0 < sliceCoeff (Fintype.card β) 1 c * pairSeq x y 1 := by
    refine mul_pos ?_ (pairSeq_one_pos hxy)
    unfold sliceCoeff
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    positivity
  have hsum : 0 < ∑ k ∈ Ico 1 (Fintype.card β), sliceCoeff (Fintype.card β) k c * pairSeq x y k :=
    hterm.trans_le (Finset.single_le_sum
      (f := fun k => sliceCoeff (Fintype.card β) k c * pairSeq x y k)
      (fun k _ => mul_nonneg (sliceCoeff_nonneg _ _ hc0.le hc1.le) (pairSeq_nonneg _ _ _))
      (Finset.mem_Ico.mpr ⟨le_rfl, hn⟩))
  have := mul_pos (card_linExt_pos_real (α := β)) hsum
  linarith

/-- **Any two slices are strongly isomorphic** ([CP22, Lemma 6.18]): `S_c` and `S_{c'}` for
`0 < c, c' < 1`. -/
theorem stronglyIsomorphic_orderSlice (hxy : x ≠ y) {c c' : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc0' : 0 < c') (hc1' : c' < 1) :
    StronglyIsomorphic (orderSlice hxy c) (orderSlice hxy c') := by
  rw [← orderSlice_minkowski hxy hc0 hc1, ← orderSlice_minkowski hxy hc0' hc1']
  exact stronglyIsomorphic_smul_add_smul _ _ (by linarith) hc0 (by linarith) hc0'

/-- A weighted mean of two numbers in `(0, 1)` lies in `(0, 1)`. -/
theorem weightedMean_mem_Ioo {c c' : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hc0' : 0 < c')
    (hc1' : c' < 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (a * c + b * c') / (a + b) ∧ (a * c + b * c') / (a + b) < 1 := by
  have hab : 0 < a + b := add_pos ha hb
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hab]
  nlinarith

omit [Fintype β] in
/-- `a S_c + b S_{c'} = (a + b) S_{c''}` with `c'' = (a c + b c') / (a + b)`, for `a, b > 0`
and `0 < c, c' < 1`. -/
theorem smul_orderSlice_add_smul (hxy : x ≠ y) {c c' : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc0' : 0 < c') (hc1' : c' < 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a • orderSlice hxy c + b • orderSlice hxy c' =
      (a + b) • orderSlice hxy ((a * c + b * c') / (a + b)) := by
  have hab : 0 < a + b := add_pos ha hb
  obtain ⟨hc''0, hc''1⟩ := weightedMean_mem_Ioo hc0 hc1 hc0' hc1' ha hb
  have hK := convex_orderSlice hxy 0
  have hL := convex_orderSlice hxy 1
  rw [← orderSlice_minkowski hxy hc0 hc1, ← orderSlice_minkowski hxy hc0' hc1',
    ← orderSlice_minkowski hxy hc''0 hc''1]
  have e1 : (a + b) * (1 - (a * c + b * c') / (a + b)) = a * (1 - c) + b * (1 - c') := by
    field_simp
    ring
  have e2 : (a + b) * ((a * c + b * c') / (a + b)) = a * c + b * c' := by
    field_simp
  simp only [smul_add, smul_smul]
  rw [e1, e2, hK.add_smul (mul_nonneg ha.le (by linarith)) (mul_nonneg hb.le (by linarith)),
    hL.add_smul (mul_nonneg ha.le hc0.le) (mul_nonneg hb.le hc0'.le), add_add_add_comm]

end Slice

end PosetSharedMiddle
