import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Slices of the order polytope

The construction of Kahn and Saks, as [vHYZ, Definition 3.1] states it: "`O_P := {t ∈ [0, 1]^P :
t_z ≤ t_z′ whenever z < z′}`", "`K := {t ∈ O_P : t_y − t_x = 0}`, `L := {t ∈ O_P :
t_y − t_x = 1}`". The slices lie in parallel hyperplanes; [vHYZ, Remark 3.3] moves them into one
space of dimension `|P| - 1` by translating `L`. Here both are instead projected to the
coordinates `P ∖ {y}`: a point `t` with `t_y - t_x = c` is recorded by `s = t|_{P ∖ {y}}`, and
`t_y = s_x + c` (`sliceExt`). Volumes below are Lebesgue measure in these coordinates.

* `orderSlice hxy c`: the slice `{t ∈ O_P : t_y - t_x = c}` in these coordinates.
* `isCompact_orderSlice`, `convex_orderSlice`, `zero_mem_orderSlice_zero`,
  `upperIndicator_mem_orderSlice_one`: `K = orderSlice hxy 0` and `L = orderSlice hxy 1` are
  convex bodies.
* `orderSlice_minkowski`: `(1 - c) K + c L = orderSlice hxy c` for `0 < c < 1`.

[vHYZ] R. van Handel, A. Yan, X. Zeng, *The extremals of the Kahn–Saks inequality*,
arXiv:2309.13434v2.
-/

namespace PosetSharedMiddle

open Set
open scoped Pointwise

section Polytope

variable (β : Type*) [PartialOrder β]

/-- The order polytope `O_P = {t ∈ [0,1]^P : t_z ≤ t_w whenever z < w}`. -/
def orderPolytope : Set (β → ℝ) :=
  {t | (∀ z w, z < w → t z ≤ t w) ∧ ∀ z, t z ∈ Icc (0 : ℝ) 1}

variable {β}

theorem convex_orderPolytope : Convex ℝ (orderPolytope β) := by
  intro t ht t' ht' a b ha hb hab
  refine ⟨fun z w hzw => ?_, fun z => ⟨?_, ?_⟩⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ht.1 z w hzw) ha)
      (mul_le_mul_of_nonneg_left (ht'.1 z w hzw) hb)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (ht.2 z).1) (mul_nonneg hb (ht'.2 z).1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * t z + b * t' z ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (ht.2 z).2 ha)
            (mul_le_mul_of_nonneg_left (ht'.2 z).2 hb)
      _ = 1 := by rw [mul_one, mul_one, hab]

theorem isClosed_orderPolytope : IsClosed (orderPolytope β) := by
  have h1 : IsClosed {t : β → ℝ | ∀ z w, z < w → t z ≤ t w} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply z) (continuous_apply w)
  have h2 : IsClosed {t : β → ℝ | ∀ z, t z ∈ Icc (0 : ℝ) 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_Icc.preimage (continuous_apply z)
  exact h1.inter h2

/-- A monotone map of `[0, 1]` into itself, applied coordinatewise, maps `O_P` into itself. -/
theorem comp_mem_orderPolytope {t : β → ℝ} (ht : t ∈ orderPolytope β) {φ : ℝ → ℝ}
    (hφ : Monotone φ) (h01 : ∀ τ ∈ Icc (0 : ℝ) 1, φ τ ∈ Icc (0 : ℝ) 1) :
    (fun z => φ (t z)) ∈ orderPolytope β :=
  ⟨fun z w hzw => hφ (ht.1 z w hzw), fun z => h01 _ (ht.2 z)⟩

end Polytope

section Ext

variable {β : Type*} [DecidableEq β] {x y : β}

/-- The point of `ℝ^P` with `t_y = s_x + c` and `t_z = s_z` for `z ≠ y`. -/
def sliceExt (hxy : x ≠ y) (c : ℝ) (s : {z // z ≠ y} → ℝ) : β → ℝ :=
  fun z => if h : z = y then s ⟨x, hxy⟩ + c else s ⟨z, h⟩

theorem sliceExt_self (hxy : x ≠ y) (c : ℝ) (s : {z // z ≠ y} → ℝ) :
    sliceExt hxy c s y = s ⟨x, hxy⟩ + c := by
  simp [sliceExt]

theorem sliceExt_of_ne (hxy : x ≠ y) (c : ℝ) (s : {z // z ≠ y} → ℝ) {z : β} (hz : z ≠ y) :
    sliceExt hxy c s z = s ⟨z, hz⟩ := by
  simp [sliceExt, hz]

theorem sliceExt_coe (hxy : x ≠ y) (c : ℝ) (s : {z // z ≠ y} → ℝ) (z : {z // z ≠ y}) :
    sliceExt hxy c s z = s z :=
  sliceExt_of_ne hxy c s z.2

/-- `sliceExt` is affine in `(c, s)`. -/
theorem sliceExt_add (hxy : x ≠ y) (a b c₁ c₂ : ℝ) (s₁ s₂ : {z // z ≠ y} → ℝ) :
    sliceExt hxy (a * c₁ + b * c₂) (a • s₁ + b • s₂) =
      a • sliceExt hxy c₁ s₁ + b • sliceExt hxy c₂ s₂ := by
  funext z
  by_cases hz : z = y
  · subst hz
    simp only [sliceExt_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [sliceExt_of_ne hxy _ _ hz]

theorem continuous_sliceExt (hxy : x ≠ y) (c : ℝ) : Continuous (sliceExt hxy c) := by
  refine continuous_pi fun z => ?_
  by_cases hz : z = y
  · subst hz
    simp only [sliceExt_self]
    exact (continuous_apply _).add continuous_const
  · simp only [sliceExt_of_ne hxy c _ hz]
    exact continuous_apply _

end Ext

section Slice

variable {β : Type*} [PartialOrder β] [DecidableEq β] {x y : β}

/-- The slice `{t ∈ O_P : t_y - t_x = c}` of the order polytope, in the coordinates
`P ∖ {y}`. -/
def orderSlice (hxy : x ≠ y) (c : ℝ) : Set ({z // z ≠ y} → ℝ) :=
  {s | sliceExt hxy c s ∈ orderPolytope β}

theorem convex_orderSlice (hxy : x ≠ y) (c : ℝ) : Convex ℝ (orderSlice hxy c) := by
  intro s hs s' hs' a b ha hb hab
  show sliceExt hxy c (a • s + b • s') ∈ orderPolytope β
  have h := sliceExt_add hxy a b c c s s'
  rw [← add_mul, hab, one_mul] at h
  rw [h]
  exact convex_orderPolytope hs hs' ha hb hab

theorem isCompact_orderSlice (hxy : x ≠ y) (c : ℝ) : IsCompact (orderSlice hxy c) := by
  have hsub : orderSlice hxy c ⊆ Set.pi univ fun _ => Icc (0 : ℝ) 1 := by
    intro s hs z _
    have h := hs.2 z
    rwa [sliceExt_coe] at h
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    (isClosed_orderPolytope.preimage (continuous_sliceExt hxy c)) hsub

/-- `K = orderSlice hxy 0` contains `0`. -/
theorem zero_mem_orderSlice_zero (hxy : x ≠ y) : (0 : {z // z ≠ y} → ℝ) ∈ orderSlice hxy 0 := by
  have h0 : sliceExt hxy 0 (0 : {z // z ≠ y} → ℝ) = 0 := by
    funext z
    by_cases hz : z = y
    · subst hz
      simp [sliceExt_self]
    · simp [sliceExt_of_ne hxy _ _ hz]
  show sliceExt hxy 0 0 ∈ orderPolytope β
  rw [h0]
  exact ⟨fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, zero_le_one⟩⟩

/-- The indicator of `{z : y ≤ z}`. -/
def upperIndicator (y : β) [DecidableRel (α := β) (· ≤ ·)] (z : {z // z ≠ y}) : ℝ :=
  if y ≤ z.1 then 1 else 0

/-- `L = orderSlice hxy 1` contains the indicator of `{z : y ≤ z}` when `y ≰ x`. -/
theorem upperIndicator_mem_orderSlice_one [DecidableRel (α := β) (· ≤ ·)] (hxy : x ≠ y)
    (hyx : ¬ y ≤ x) : upperIndicator y ∈ orderSlice hxy 1 := by
  have h : sliceExt hxy 1 (upperIndicator y) = fun z => if y ≤ z then 1 else 0 := by
    funext z
    by_cases hz : z = y
    · subst hz
      simp [sliceExt_self, upperIndicator, hyx]
    · simp [sliceExt_of_ne hxy _ _ hz, upperIndicator]
  show sliceExt hxy 1 (upperIndicator y) ∈ orderPolytope β
  rw [h]
  refine ⟨fun z w hzw => ?_, fun z => ?_⟩
  · by_cases hz : y ≤ z
    · simp [hz, hz.trans hzw.le]
    · by_cases hw : y ≤ w <;> simp [hz, hw]
  · by_cases hz : y ≤ z <;> simp [hz]

/-! ### The Minkowski decomposition -/

/-- `max 0 (min (τ - γ) c)`: the part of `τ` in the window `[γ, γ + c]`. -/
def windowPart (γ c τ : ℝ) : ℝ :=
  max 0 (min (τ - γ) c)

theorem windowPart_mono (γ c : ℝ) : Monotone (windowPart γ c) := fun τ τ' h =>
  max_le_max le_rfl (min_le_min (by linarith) le_rfl)

theorem sub_windowPart_mono (γ c : ℝ) : Monotone fun τ => τ - windowPart γ c τ := by
  intro τ τ' h
  simp only [windowPart, max_def, min_def]
  split_ifs <;> linarith

theorem windowPart_mem (γ : ℝ) {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    windowPart γ c τ / c ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (le_max_left _ _) hc.le, (div_le_one hc).mpr ?_⟩
  exact max_le hc.le (min_le_right _ _)

theorem sub_windowPart_mem {γ c : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ + c ≤ 1) (hc1 : c < 1) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (τ - windowPart γ c τ) / (1 - c) ∈ Icc (0 : ℝ) 1 := by
  have h1c : 0 < 1 - c := by linarith
  have hlo : 0 ≤ τ - windowPart γ c τ := by
    simp only [windowPart, max_def, min_def]
    split_ifs <;> linarith [hτ.1]
  have hhi : τ - windowPart γ c τ ≤ 1 - c := by
    simp only [windowPart, max_def, min_def]
    split_ifs <;> linarith [hτ.2]
  exact ⟨div_nonneg hlo h1c.le, (div_le_one h1c).mpr hhi⟩

/-- **Minkowski decomposition**: `(1 - c) K + c L = {t ∈ O_P : t_y - t_x = c}` for `0 < c < 1`,
with `K`, `L` of [vHYZ, Definition 3.1]. A point `t` of the slice splits as `(1 - c) k + c l` with
`l = windowPart(t_x, c, t) / c ∈ L` and `k = (t - windowPart(t_x, c, t)) / (1 - c) ∈ K`. -/
theorem orderSlice_minkowski (hxy : x ≠ y) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (1 - c) • orderSlice hxy 0 + c • orderSlice hxy 1 = orderSlice hxy c := by
  ext s
  rw [Set.mem_add]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
    show sliceExt hxy c ((1 - c) • k + c • l) ∈ orderPolytope β
    have h := sliceExt_add hxy (1 - c) c 0 1 k l
    rw [mul_zero, zero_add, mul_one] at h
    rw [h]
    exact convex_orderPolytope hk hl (by linarith) hc0.le (by ring)
  · intro hs
    have hs' : sliceExt hxy c s ∈ orderPolytope β := hs
    set γ := s ⟨x, hxy⟩ with hγ
    have hγ0 : 0 ≤ γ := by
      have h := (hs'.2 x).1
      rwa [sliceExt_of_ne hxy c s hxy] at h
    have hγ1 : γ + c ≤ 1 := by
      have h := (hs'.2 y).2
      rwa [sliceExt_self] at h
    let l : {z // z ≠ y} → ℝ := fun z => windowPart γ c (s z) / c
    let k : {z // z ≠ y} → ℝ := fun z => (s z - windowPart γ c (s z)) / (1 - c)
    have hwx : windowPart γ c γ = 0 := by simp [windowPart, hc0.le]
    have hwy : windowPart γ c (γ + c) = c := by simp [windowPart, hc0.le]
    refine ⟨(1 - c) • k, ⟨k, ?_, rfl⟩, c • l, ⟨l, ?_, rfl⟩, ?_⟩
    · have hk : sliceExt hxy 0 k =
          fun z => (sliceExt hxy c s z - windowPart γ c (sliceExt hxy c s z)) / (1 - c) := by
        funext z
        by_cases hz : z = y
        · subst hz
          simp only [sliceExt_self, add_zero, k, hwx, hwy, ← hγ]
          ring
        · simp only [sliceExt_of_ne hxy _ _ hz, k]
      show sliceExt hxy 0 k ∈ orderPolytope β
      rw [hk]
      refine comp_mem_orderPolytope (φ := fun τ => (τ - windowPart γ c τ) / (1 - c)) hs' ?_
        fun τ hτ => sub_windowPart_mem hγ0 hγ1 hc1 hτ
      intro τ τ' h
      exact div_le_div_of_nonneg_right (sub_windowPart_mono γ c h) (by linarith)
    · have hl : sliceExt hxy 1 l = fun z => windowPart γ c (sliceExt hxy c s z) / c := by
        funext z
        by_cases hz : z = y
        · subst hz
          simp only [sliceExt_self, l, hwx, hwy, ← hγ]
          field_simp
          ring
        · simp only [sliceExt_of_ne hxy _ _ hz, l]
      show sliceExt hxy 1 l ∈ orderPolytope β
      rw [hl]
      refine comp_mem_orderPolytope (φ := fun τ => windowPart γ c τ / c) hs' ?_
        fun τ _ => windowPart_mem γ hc0 τ
      intro τ τ' h
      exact div_le_div_of_nonneg_right (windowPart_mono γ c h) hc0.le
    · funext z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, k, l]
      field_simp
      ring

end Slice

end PosetSharedMiddle
