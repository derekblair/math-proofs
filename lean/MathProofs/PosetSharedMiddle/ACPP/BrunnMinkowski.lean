import MathProofs.PosetSharedMiddle.ACPP.PrekopaLeindler
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The Brunn–Minkowski inequality

For nonempty compact `A, B ⊂ ℝⁿ` (`ℝⁿ = Fin n → ℝ`, Lebesgue measure `volume`) and
`0 < θ < 1`:

* `brunnMinkowski_mul`: `vol(C) ≥ vol(A)^{1-θ} vol(B)^θ` for every measurable
  `C ⊇ (1 - θ) A + θ B` (the multiplicative form; `A`, `B` may be empty here);
* `brunnMinkowski`: `vol((1 - θ) A + θ B)^{1/n} ≥ (1 - θ) vol(A)^{1/n} + θ vol(B)^{1/n}`;
* `brunnMinkowski_add`: `vol(A + B)^{1/n} ≥ vol(A)^{1/n} + vol(B)^{1/n}` for `n ≥ 1`;
* `brunnMinkowski_plane`: `√area(A + B) ≥ √area(A) + √area(B)` for `A, B ⊂ ℝ²`.

`brunnMinkowski_mul` is proved by induction on `n`, slicing by the hyperplanes `x₀ = s` and
applying the one-dimensional Prékopa–Leindler inequality (`prekopaLeindler_line`,
`PrekopaLeindler.lean`) to the volumes of the slices. `brunnMinkowski` follows by rescaling `A`
and `B` to volume `1`, or, when one of them has volume `0`, from a translate of a dilate of the
other.

## Sources

[Ball] K. Ball, *An elementary introduction to modern convex geometry*, in *Flavors of
Geometry*, MSRI Publications 31 (1997), Lecture 5, pp. 27–32 (the `λ` of Theorem 5.2 is the
`λ ∈ (0, 1)` of the preceding paragraph, "where `s = (1 − λ)r + λt` for some `λ ∈ (0, 1)`"):

* "**Theorem 5.2** (Brunn–Minkowski inequality). If `A` and `B` are nonempty compact subsets of
  `ℝⁿ` then `vol((1 − λ)A + λB)^{1/n} ≥ (1 − λ) vol(A)^{1/n} + λ vol(B)^{1/n}`."
* "So the Brunn–Minkowski inequality implies that, for compact sets `A` and `B` and
  `λ ∈ (0, 1)`, `vol((1 − λ)A + λB) ≥ vol(A)^{1−λ} vol(B)^λ`. (5.1) Although this
  multiplicative Brunn–Minkowski inequality is weaker than the Brunn–Minkowski inequality for
  particular `A`, `B`, and `λ`, if one knows (5.1) for all `A`, `B`, and `λ` one can easily
  deduce the Brunn–Minkowski inequality for all `A`, `B`, and `λ`. This deduction will be left
  for the reader."
* From the proof of Theorem 5.4: "Suppose `A` and `B` are two such sets and, for convenience,
  write `C = (1 − λ)A + λB`. Choose a unit vector `u` and, as before, let `H_r` be the
  hyperplane `{x ∈ ℝⁿ : ⟨x, u⟩ = r}` perpendicular to `u` at "position" `r`. Let `A_r` denote
  the slice `A ∩ H_r` and similarly for `B` and `C`, and regard these as subsets of `ℝⁿ⁻¹`. If
  `r` and `t` are real numbers, and if `s = (1−λ)r+λt`, the slice `C_s` includes
  `(1−λ)A_r +λB_t`. [...] By the inductive hypothesis in `ℝⁿ⁻¹`,
  `vol(C_s) ≥ vol(A_r)^{1−λ} . vol(B_t)^λ`. Let `f`, `g`, and `m` be the functions on the line,
  given by `f(x) = vol(A_x)`, `g(x) = vol(B_x)`, `m(x) = vol(C_x)`. Then, for `r`, `s`, and `t`
  as above, `m(s) ≥ f(r)^{1−λ} g(t)^λ`. By the one-dimensional Prékopa–Leindler inequality,
  `∫ m ≥ (∫ f)^{1−λ} (∫ g)^λ`. But this is exactly the statement
  `vol(C) ≥ vol(A)^{1−λ} vol(B)^λ`, so the inductive step is complete."

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §6.5:
"**Theorem 6.16** (Brunn–Minkowski inequality in `ℝ²`). Let `A, B ⊂ ℝ²` be two convex polygons
in the plane. Then `√area(A + B) ≥ √area(A) + √area(B)`."

## From the sources to Lean

`brunnMinkowski` is Theorem 5.2 with `λ = θ` (for `n = 0` both sides are `1`). `brunnMinkowski_mul`
is (5.1) for compact `A`, `B`, with any measurable `C ⊇ (1 - θ) A + θ B` in place of
`(1 - θ) A + θ B` (which is compact, hence measurable); it is proved by Ball's induction with
`u` the first coordinate vector, the slice `A_r` being `{x ∈ ℝⁿ⁻¹ | (r, x) ∈ A}`. The slices of
a compact set are compact and their volumes are bounded, so `prekopaLeindler_line` (bounded
functions) applies. The deduction of Theorem 5.2 from (5.1) that Ball leaves to the reader is
`brunnMinkowski`'s proof. `brunnMinkowski_plane` is Theorem 6.16 of [CP22] for all nonempty
compact `A, B ⊂ ℝ²`, convex polygons in particular (`IsPolytope.isConvexBody`,
`StronglyIsomorphic.lean`), with `area = volume`.
-/

namespace PosetSharedMiddle

open MeasureTheory Set
open scoped ENNReal Pointwise

/-- `Fin.cons` commutes with linear combinations. -/
theorem finCons_smul_add_smul {n : ℕ} (a b s s' : ℝ) (x y : Fin n → ℝ) :
    (Fin.cons (a * s + b * s') (a • x + b • y) : Fin (n + 1) → ℝ) =
      a • (Fin.cons s x : Fin (n + 1) → ℝ) + b • (Fin.cons s' y : Fin (n + 1) → ℝ) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- **The multiplicative Brunn–Minkowski inequality** ([Ball, (5.1)]) for compact sets: if
`A, B ⊂ ℝⁿ` are compact, `0 < θ < 1`, and the measurable set `C` contains `(1 - θ) A + θ B`,
then `vol(C) ≥ vol(A)^{1-θ} vol(B)^θ`. By induction on `n` ([Ball, proof of Thm 5.4]): the slices
`x₀ = s` of `A`, `B`, `C` satisfy the hypotheses in `ℝⁿ⁻¹`, so their volumes satisfy those of
`prekopaLeindler_line`, whose conclusion is the claim. -/
theorem brunnMinkowski_mul {n : ℕ} {A B C : Set (Fin n → ℝ)} (hA : IsCompact A)
    (hB : IsCompact B) (hC : MeasurableSet C) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hABC : ∀ x ∈ A, ∀ y ∈ B, (1 - θ) • x + θ • y ∈ C) :
    volume A ^ (1 - θ) * volume B ^ θ ≤ volume C := by
  induction n with
  | zero =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [ENNReal.zero_rpow_of_pos (sub_pos.2 hθ1)]
    rcases B.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp [ENNReal.zero_rpow_of_pos hθ0]
    have hCu : C = univ :=
      eq_univ_of_forall fun z => Subsingleton.elim ((1 - θ) • x + θ • y) z ▸ hABC x hx y hy
    have h1 : volume (univ : Set (Fin 0 → ℝ)) = 1 := by simp [volume_pi]
    calc volume A ^ (1 - θ) * volume B ^ θ ≤ 1 ^ (1 - θ) * 1 ^ θ := by
          gcongr
          · exact h1 ▸ measure_mono (subset_univ A)
          · exact h1 ▸ measure_mono (subset_univ B)
      _ = volume C := by rw [hCu, h1]; simp
  | succ n ih =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with he_def
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he_symm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p => by
      simp [he_def, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rfl
    -- slicing a set of `ℝ^{n+1}` by the hyperplanes `x 0 = s`
    have hvol : ∀ S : Set (Fin (n + 1) → ℝ), MeasurableSet S →
        volume S = ∫⁻ s, volume {x : Fin n → ℝ | (Fin.cons s x : Fin (n + 1) → ℝ) ∈ S} := by
      intro S hS
      have hS' : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
      calc volume S = volume (e ⁻¹' (e.symm ⁻¹' S)) := by
            congr 1; ext x; simp
        _ = volume (e.symm ⁻¹' S) := he.measure_preimage_equiv _
        _ = ∫⁻ s, volume (Prod.mk s ⁻¹' (e.symm ⁻¹' S)) := by
            rw [Measure.volume_eq_prod, Measure.prod_apply hS']
        _ = _ := by
            congr 1; ext s; congr 1; ext x; simp [he_symm]
    have hmeas : ∀ S : Set (Fin (n + 1) → ℝ), MeasurableSet S →
        Measurable fun s => volume {x : Fin n → ℝ | (Fin.cons s x : Fin (n + 1) → ℝ) ∈ S} := by
      intro S hS
      have := measurable_measure_prodMk_left (ν := (volume : Measure (Fin n → ℝ)))
        (e.symm.measurable hS)
      convert this using 3 with s
      ext x; simp [he_symm]
    have hsub : ∀ (S : Set (Fin (n + 1) → ℝ)) (s : ℝ),
        {x : Fin n → ℝ | (Fin.cons s x : Fin (n + 1) → ℝ) ∈ S} ⊆ Fin.tail '' S :=
      fun S s x hx => ⟨_, hx, Fin.tail_cons _ _⟩
    have htail : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → Fin n → ℝ) :=
      continuous_pi fun j => continuous_apply j.succ
    have hcpt : ∀ S : Set (Fin (n + 1) → ℝ), IsCompact S → ∀ s : ℝ,
        IsCompact {x : Fin n → ℝ | (Fin.cons s x : Fin (n + 1) → ℝ) ∈ S} :=
      fun S hS s => (hS.image htail).of_isClosed_subset
        (hS.isClosed.preimage (continuous_const.finCons continuous_id)) (hsub S s)
    have hbdd : ∀ S : Set (Fin (n + 1) → ℝ), IsCompact S →
        ⨆ s, volume {x : Fin n → ℝ | (Fin.cons s x : Fin (n + 1) → ℝ) ∈ S} ≠ ∞ :=
      fun S hS => ne_top_of_le_ne_top (hS.image htail).measure_lt_top.ne
        (iSup_le fun s => measure_mono (hsub S s))
    rw [hvol A hA.measurableSet, hvol B hB.measurableSet, hvol C hC]
    refine prekopaLeindler_line (hmeas A hA.measurableSet) (hmeas B hB.measurableSet)
      (hmeas C hC) (hbdd A hA) (hbdd B hB) hθ0 hθ1 fun s s' => ?_
    refine ih (hcpt A hA s) (hcpt B hB s')
      ((continuous_const.finCons continuous_id).measurable hC) ?_
    intro x hx y hy
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [finCons_smul_add_smul]
    exact hABC _ hx _ hy


/-- Lebesgue measure scales by `|r|ⁿ` under `x ↦ r • x` on `ℝⁿ`. -/
theorem volume_smul_fin {n : ℕ} (r : ℝ) (T : Set (Fin n → ℝ)) :
    volume (r • T) = ENNReal.ofReal (|r| ^ n) * volume T := by
  rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_pow]

/-- `(rⁿ)^{1/n} = r` for `r ≥ 0`, in `[0, ∞]`. -/
theorem ofReal_pow_rpow_inv {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (r ^ n) ^ (n : ℝ)⁻¹ = ENNReal.ofReal r := by
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hr n) (by positivity),
    Real.pow_rpow_inv_natCast hr hn]

/-- **The Brunn–Minkowski inequality** ([Ball, Thm 5.2]): if `A, B ⊂ ℝⁿ` are nonempty and
compact and `0 < θ < 1`, then
`vol((1 - θ) A + θ B)^{1/n} ≥ (1 - θ) vol(A)^{1/n} + θ vol(B)^{1/n}`. If `vol(A) = 0`, the set
contains a translate of `θ B`, of volume `θⁿ vol(B)`, and symmetrically. Otherwise rescale `A`
and `B` to volume `1`: with `α = vol(A)^{1/n}`, `β = vol(B)^{1/n}`, `κ = (1 - θ) α + θ β` and
`μ = θ β / κ`, `(1 - μ) α⁻¹ A + μ β⁻¹ B = κ⁻¹ ((1 - θ) A + θ B)`, so `brunnMinkowski_mul` gives
`vol((1 - θ) A + θ B) ≥ κⁿ`. -/
theorem brunnMinkowski {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ENNReal.ofReal (1 - θ) * volume A ^ (n : ℝ)⁻¹ + ENNReal.ofReal θ * volume B ^ (n : ℝ)⁻¹ ≤
      volume ((1 - θ) • A + θ • B) ^ (n : ℝ)⁻¹ := by
  have hθ1' : 0 < 1 - θ := sub_pos.2 hθ1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [← ENNReal.ofReal_add hθ1'.le hθ0.le]
  have hn0 : n ≠ 0 := hn.ne'
  have hp : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  set S := (1 - θ) • A + θ • B with hS_def
  -- one of the two volumes vanishes: a translate of a dilate of the other body lies in `S`
  rcases eq_or_ne (volume A) 0 with hA0 | hA0
  · obtain ⟨a, ha⟩ := hAne
    have hsub : (fun z => (1 - θ) • a + z) '' (θ • B) ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩; exact add_mem_add (smul_mem_smul_set ha) hz
    have hvol : ENNReal.ofReal (θ ^ n) * volume B ≤ volume S := by
      calc ENNReal.ofReal (θ ^ n) * volume B = volume (θ • B) := by
            rw [volume_smul_fin, abs_of_pos hθ0]
        _ = volume ((fun z => (1 - θ) • a + z) '' (θ • B)) := by
            rw [image_add_left, measure_preimage_add]
        _ ≤ volume S := measure_mono hsub
    calc ENNReal.ofReal (1 - θ) * volume A ^ (n : ℝ)⁻¹ + ENNReal.ofReal θ * volume B ^ (n : ℝ)⁻¹
        = (ENNReal.ofReal (θ ^ n) * volume B) ^ (n : ℝ)⁻¹ := by
          rw [hA0, ENNReal.zero_rpow_of_pos hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
            ofReal_pow_rpow_inv hn0 hθ0.le]
          simp
      _ ≤ volume S ^ (n : ℝ)⁻¹ := ENNReal.rpow_le_rpow hvol hp.le
  rcases eq_or_ne (volume B) 0 with hB0 | hB0
  · obtain ⟨b, hb⟩ := hBne
    have hsub : (fun z => z + θ • b) '' ((1 - θ) • A) ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩; exact add_mem_add hz (smul_mem_smul_set hb)
    have hvol : ENNReal.ofReal ((1 - θ) ^ n) * volume A ≤ volume S := by
      calc ENNReal.ofReal ((1 - θ) ^ n) * volume A = volume ((1 - θ) • A) := by
            rw [volume_smul_fin, abs_of_pos hθ1']
        _ = volume ((fun z => z + θ • b) '' ((1 - θ) • A)) := by
            rw [image_add_right, measure_preimage_add_right]
        _ ≤ volume S := measure_mono hsub
    calc ENNReal.ofReal (1 - θ) * volume A ^ (n : ℝ)⁻¹ + ENNReal.ofReal θ * volume B ^ (n : ℝ)⁻¹
        = (ENNReal.ofReal ((1 - θ) ^ n) * volume A) ^ (n : ℝ)⁻¹ := by
          rw [hB0, ENNReal.zero_rpow_of_pos hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
            ofReal_pow_rpow_inv hn0 hθ1'.le]
          simp
      _ ≤ volume S ^ (n : ℝ)⁻¹ := ENNReal.rpow_le_rpow hvol hp.le
  -- both volumes are positive: rescale to volume one and apply the multiplicative form
  have hAt : volume A ≠ ∞ := hA.measure_lt_top.ne
  have hBt : volume B ≠ ∞ := hB.measure_lt_top.ne
  set a := (volume A).toReal with ha_def
  set b := (volume B).toReal with hb_def
  have ha : 0 < a := ENNReal.toReal_pos hA0 hAt
  have hb : 0 < b := ENNReal.toReal_pos hB0 hBt
  set α := a ^ (n : ℝ)⁻¹ with hα_def
  set β := b ^ (n : ℝ)⁻¹ with hβ_def
  have hα : 0 < α := Real.rpow_pos_of_pos ha _
  have hβ : 0 < β := Real.rpow_pos_of_pos hb _
  have hαn : α ^ n = a := Real.rpow_inv_natCast_pow ha.le hn0
  have hβn : β ^ n = b := Real.rpow_inv_natCast_pow hb.le hn0
  set κ := (1 - θ) * α + θ * β with hκ_def
  have hκ : 0 < κ := by positivity
  set μ := θ * β / κ with hμ_def
  have hμ0 : 0 < μ := by positivity
  have hμ1 : μ < 1 := by
    rw [hμ_def, div_lt_one hκ]; nlinarith
  have h1 : (1 - μ) * α⁻¹ = κ⁻¹ * (1 - θ) := by
    rw [hμ_def]; field_simp; ring
  have h2 : μ * β⁻¹ = κ⁻¹ * θ := by
    rw [hμ_def]; field_simp
  have hunit : ∀ (r : ℝ) (T : Set (Fin n → ℝ)), 0 < r → volume T = ENNReal.ofReal (r ^ n) →
      volume (r⁻¹ • T) = 1 := by
    intro r T hr hT
    rw [volume_smul_fin, hT, abs_of_pos (inv_pos.2 hr), ← ENNReal.ofReal_mul (by positivity),
      inv_pow, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hA1 : volume (α⁻¹ • A) = 1 :=
    hunit α A hα (by rw [hαn, ha_def, ENNReal.ofReal_toReal hAt])
  have hB1 : volume (β⁻¹ • B) = 1 :=
    hunit β B hβ (by rw [hβn, hb_def, ENNReal.ofReal_toReal hBt])
  have hScpt : IsCompact S := (hA.smul _).add (hB.smul _)
  have hmul := brunnMinkowski_mul (hA.smul α⁻¹) (hB.smul β⁻¹)
    (hScpt.smul κ⁻¹).measurableSet hμ0 hμ1 (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine ⟨(1 - θ) • x + θ • y, add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy), ?_⟩
      simp only [smul_add, smul_smul, h1, h2])
  rw [hA1, hB1, ENNReal.one_rpow, ENNReal.one_rpow, one_mul, volume_smul_fin,
    abs_of_pos (inv_pos.2 hκ)] at hmul
  have hSκ : ENNReal.ofReal (κ ^ n) ≤ volume S := by
    calc ENNReal.ofReal (κ ^ n) = ENNReal.ofReal (κ ^ n) * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal (κ ^ n) * (ENNReal.ofReal (κ⁻¹ ^ n) * volume S) := by gcongr
      _ = volume S := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
          mul_inv_cancel₀ hκ.ne', one_pow, ENNReal.ofReal_one, one_mul]
  calc ENNReal.ofReal (1 - θ) * volume A ^ (n : ℝ)⁻¹ + ENNReal.ofReal θ * volume B ^ (n : ℝ)⁻¹
      = ENNReal.ofReal κ := by
        rw [← ENNReal.ofReal_toReal hAt, ← ENNReal.ofReal_toReal hBt,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ← ha_def, ← hb_def,
          ← hα_def, ← hβ_def, ← ENNReal.ofReal_mul hθ1'.le, ← ENNReal.ofReal_mul hθ0.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = ENNReal.ofReal (κ ^ n) ^ (n : ℝ)⁻¹ := (ofReal_pow_rpow_inv hn0 hκ.le).symm
    _ ≤ volume S ^ (n : ℝ)⁻¹ := ENNReal.rpow_le_rpow hSκ hp.le


/-- The Brunn–Minkowski inequality in the form `vol(A + B)^{1/n} ≥ vol(A)^{1/n} + vol(B)^{1/n}`,
for nonempty compact `A, B ⊂ ℝⁿ`, `n ≥ 1`: `brunnMinkowski` with `θ = 1/2`. -/
theorem brunnMinkowski_add {n : ℕ} (hn : n ≠ 0) {A B : Set (Fin n → ℝ)} (hA : IsCompact A)
    (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    volume A ^ (n : ℝ)⁻¹ + volume B ^ (n : ℝ)⁻¹ ≤ volume (A + B) ^ (n : ℝ)⁻¹ := by
  have h := brunnMinkowski hA hB hAne hBne (θ := 1 / 2) (by norm_num) (by norm_num)
  have hset : (1 - 1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = (1 / 2 : ℝ) • (A + B) := by
    rw [smul_add]; norm_num
  have hp : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  rw [hset, volume_smul_fin, ENNReal.mul_rpow_of_nonneg _ _ hp,
    ofReal_pow_rpow_inv hn (abs_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← mul_add] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) ENNReal.ofReal_ne_top).1 h

/-- **The Brunn–Minkowski inequality in the plane** ([CP22, Thm 6.16]):
`√area(A + B) ≥ √area(A) + √area(B)` for nonempty compact `A, B ⊂ ℝ²`, in particular for convex
polygons; `area` is `volume`, finite on compact sets. `brunnMinkowski_add` with `n = 2`. -/
theorem brunnMinkowski_plane {A B : Set (Fin 2 → ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    √(volume A).toReal + √(volume B).toReal ≤ √(volume (A + B)).toReal := by
  have h := brunnMinkowski_add two_ne_zero hA hB hAne hBne
  have hAt : volume A ≠ ∞ := hA.measure_lt_top.ne
  have hBt : volume B ≠ ∞ := hB.measure_lt_top.ne
  have hABt : volume (A + B) ≠ ∞ := (hA.add hB).measure_lt_top.ne
  have h2 : ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [h2] at h
  have := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hABt) h
  rwa [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAt)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBt), ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow] at this

end PosetSharedMiddle
