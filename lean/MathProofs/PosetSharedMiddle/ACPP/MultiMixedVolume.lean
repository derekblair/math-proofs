import MathProofs.PosetSharedMiddle.ACPP.Ridges
import Mathlib.GroupTheory.Perm.Fin

/-!
# Multi-polytope Minkowski theorem and mixed volumes

This module extends Minkowski's theorem (`MixedVolume.lean`) from two polytopes to an arbitrary
finite tuple `P : Fin r → Set (Fin n → ℝ)` of polytopes, defines the multi-polytope mixed volume
`multiMixedVolume (P : Fin n → Set (Fin n → ℝ)) : ℝ` via polarization, and establishes its
fundamental properties:

* `minkowski_volume_finsetSum_smul`: for `r` polytopes `P_1, …, P_r ⊂ ℝⁿ` there exist nonnegative
  coefficients `c : (Fin n → Fin r) → ℝ` with
  `vol(∑ k, λ_k • P_k) = ∑_{α : Fin n → Fin r} c α ∏ t, λ (α t)` for all `λ_k > 0`, and by
  monotone intersection (`tendsto_volume_add_inv_smul`) for all `λ_k ≥ 0`.
* `multiMixedVolume`: `V(P_1, …, P_n) = (1 / n!) ∑_{S ⊆ Fin n} (-1)^{n - |S|} vol(∑_{k ∈ S} P_k)`.
* `multiMixedVolume_comp_equiv`: symmetry under permutations of the `n` arguments.
* `multiMixedVolume_add_singleton`: translation invariance in each argument.
* `multiMixedVolume_image`: linear isomorphism scaling `V(F P_1, …, F P_n) = |det F| V(P_1, …, P_n)`.
* `multiMixedVolume_nonneg`: nonnegativity `0 ≤ V(P_1, …, P_n)`.
* `volume_finsetSum_smul_eq_multiMixedVolume`: Minkowski's theorem ([CP22, Thm 6.1]) with
  `multiMixedVolume` as its symmetric coefficients, for all `λ_k ≥ 0`.
* `multiMixedVolume_update_smul_add_smul`: multilinearity in each slot (`a, b ≥ 0`).
* `multiMixedVolume_const`: `V(K, …, K) = vol(K)`.
* `multiMixedVolume_eq_mixedVolume`: agreement with the two-polytope `mixedVolume K L i`.

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §6.1,
Theorem 6.1 (Minkowski):
`Vol_n(λ₁ K₁ + ⋯ + λ_r K_r) = ∑_{1 ≤ i₁, …, i_n ≤ r} V(K_{i₁}, …, K_{i_n}) λ_{i₁} ⋯ λ_{i_n}`,
where `V(·)` is nonnegative, symmetric, translation-invariant, multilinear, and `V(K, …, K) = Vol_n(K)`.
-/

namespace PosetSharedMiddle

open MeasureTheory Set Finset Filter Topology
open scoped Pointwise

/-! ### Homogeneous forms and polarization -/

section MultiForm

/-- The homogeneous form of degree `n` in `r` variables with coefficient function `c`:
`∑_{α : Fin n → Fin r} c α ∏_{t : Fin n} lam (α t)`. -/
def multiForm (n r : ℕ) (c : (Fin n → Fin r) → ℝ) (lam : Fin r → ℝ) : ℝ :=
  ∑ α : Fin n → Fin r, c α * ∏ t : Fin n, lam (α t)

theorem multiForm_nonneg {n r : ℕ} {c : (Fin n → Fin r) → ℝ} (hc : ∀ α, 0 ≤ c α)
    {lam : Fin r → ℝ} (hlam : ∀ k, 0 ≤ lam k) : 0 ≤ multiForm n r c lam :=
  Finset.sum_nonneg fun α _ =>
    mul_nonneg (hc α) (Finset.prod_nonneg fun t _ => hlam (α t))

theorem multiForm_zero (n r : ℕ) (lam : Fin r → ℝ) : multiForm n r 0 lam = 0 := by
  simp [multiForm]

theorem multiForm_sum {ι : Type*} (n r : ℕ) (s : Finset ι) (c : ι → (Fin n → Fin r) → ℝ)
    (lam : Fin r → ℝ) :
    multiForm n r (fun α => ∑ u ∈ s, c u α) lam = ∑ u ∈ s, multiForm n r (c u) lam := by
  simp only [multiForm, Finset.sum_mul]
  exact Finset.sum_comm

theorem multiForm_const_mul (n r : ℕ) (a : ℝ) (c : (Fin n → Fin r) → ℝ) (lam : Fin r → ℝ) :
    multiForm n r (fun α => a * c α) lam = a * multiForm n r c lam := by
  simp only [multiForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- Lifting a degree-`m` coefficient function by a linear form `h : Fin r → ℝ`. -/
def multiLift {m r : ℕ} (h : Fin r → ℝ) (c : (Fin m → Fin r) → ℝ) :
    (Fin (m + 1) → Fin r) → ℝ :=
  fun α => h (α 0) * c (fun t => α t.succ)

theorem multiLift_nonneg {m r : ℕ} {h : Fin r → ℝ} {c : (Fin m → Fin r) → ℝ}
    (hh : ∀ k, 0 ≤ h k) (hc : ∀ β, 0 ≤ c β) (α : Fin (m + 1) → Fin r) :
    0 ≤ multiLift h c α :=
  mul_nonneg (hh (α 0)) (hc _)

/-- Multiplying a degree-`m` homogeneous form by a linear form produces a degree-`(m + 1)`
homogeneous form with coefficients `multiLift h c`. -/
theorem mul_multiForm (m r : ℕ) (h : Fin r → ℝ) (c : (Fin m → Fin r) → ℝ) (lam : Fin r → ℝ) :
    (∑ k : Fin r, lam k * h k) * multiForm m r c lam =
      multiForm (m + 1) r (multiLift h c) lam := by
  unfold multiForm multiLift
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  let e : (Fin r × (Fin m → Fin r)) ≃ (Fin (m + 1) → Fin r) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun α => (α 0, fun t => α t.succ)
      left_inv := fun ⟨k, β⟩ => by
        ext
        · rfl
        · simp
      right_inv := fun α => by
        funext i
        refine Fin.cases ?_ (fun t => ?_) i <;> simp }
  rw [Finset.univ_product_univ]
  refine Fintype.sum_equiv e _ _ fun ⟨k, β⟩ => ?_
  change lam k * h k * (c β * ∏ t : Fin m, lam (β t)) =
    h ((Fin.cons k β : Fin (m + 1) → Fin r) 0) * c (fun t => (Fin.cons k β : Fin (m + 1) → Fin r) t.succ) *
      ∏ t : Fin (m + 1), lam ((Fin.cons k β : Fin (m + 1) → Fin r) t)
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Symmetrizing the coefficients of a homogeneous form leaves the form unchanged. -/
noncomputable def multiSymm {n r : ℕ} (c : (Fin n → Fin r) → ℝ) : (Fin n → Fin r) → ℝ :=
  fun α => (∑ σ : Equiv.Perm (Fin n), c (α ∘ σ)) / (n.factorial : ℝ)

theorem multiSymm_comp_equiv {n r : ℕ} (c : (Fin n → Fin r) → ℝ) (α : Fin n → Fin r)
    (τ : Equiv.Perm (Fin n)) :
    multiSymm c (α ∘ τ) = multiSymm c α := by
  unfold multiSymm
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => c (α ∘ σ))

theorem multiSymm_nonneg {n r : ℕ} {c : (Fin n → Fin r) → ℝ} (hc : ∀ α, 0 ≤ c α)
    (α : Fin n → Fin r) : 0 ≤ multiSymm c α :=
  div_nonneg (Finset.sum_nonneg fun σ _ => hc (α ∘ σ)) (Nat.cast_nonneg _)

theorem multiForm_multiSymm (n r : ℕ) (c : (Fin n → Fin r) → ℝ) (lam : Fin r → ℝ) :
    multiForm n r (multiSymm c) lam = multiForm n r c lam := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  unfold multiForm multiSymm
  have h1 : ∀ α : Fin n → Fin r,
      (∑ σ : Equiv.Perm (Fin n), c (α ∘ σ)) / (n.factorial : ℝ) * ∏ t : Fin n, lam (α t) =
      (∑ σ : Equiv.Perm (Fin n), c (α ∘ σ) * ∏ t : Fin n, lam (α (σ t))) / (n.factorial : ℝ) := by
    intro α
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    exact (Equiv.prod_comp σ (fun t => lam (α t))).symm
  simp_rw [h1]
  rw [← Finset.sum_div, Finset.sum_comm]
  have h2 : ∀ σ : Equiv.Perm (Fin n),
      (∑ α : Fin n → Fin r, c (α ∘ σ) * ∏ t : Fin n, lam (α (σ t))) =
      ∑ α : Fin n → Fin r, c α * ∏ t : Fin n, lam (α t) := by
    intro σ
    let e : (Fin n → Fin r) ≃ (Fin n → Fin r) := Equiv.arrowCongr σ (Equiv.refl (Fin r))
    have he : ∀ α : Fin n → Fin r, e.symm α = α ∘ σ := fun _ => rfl
    exact Equiv.sum_comp e.symm (fun α => c α * ∏ t : Fin n, lam (α t))
  simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem continuous_multiForm (n r : ℕ) (c : (Fin n → Fin r) → ℝ) :
    Continuous (multiForm n r c) := by
  unfold multiForm
  fun_prop

/-- Alternating sum over subsets of a finite set: `∑_{R ⊆ A} (-1)^{|A| - |R|} = [A = ∅]`. -/
theorem sum_powerset_neg_one_pow_sub {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    ∑ R ∈ A.powerset, (-1 : ℝ) ^ (A.card - R.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
        rw [Finset.card_insert_of_notMem ha]
        simp only [hne, ite_false]
        have h1 : ∑ R ∈ s.powerset, (-1 : ℝ) ^ (s.card + 1 - R.card) =
            - ∑ R ∈ s.powerset, (-1 : ℝ) ^ (s.card - R.card) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun R hR => ?_
          have hle : R.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hR)
          rw [show s.card + 1 - R.card = (s.card - R.card) + 1 by omega, pow_succ]
          ring
        have h2 : ∑ R ∈ s.powerset.image (insert a), (-1 : ℝ) ^ (s.card + 1 - R.card) =
            ∑ R ∈ s.powerset, (-1 : ℝ) ^ (s.card - R.card) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun R hR => ?_
            have haR : a ∉ R := fun h => ha (Finset.mem_powerset.mp hR h)
            rw [Finset.card_insert_of_notMem haR]
            simp
          · intro R₁ hR₁ R₂ hR₂ heq
            have h1' : a ∉ R₁ := fun h => ha (Finset.mem_powerset.mp hR₁ h)
            have h2' : a ∉ R₂ := fun h => ha (Finset.mem_powerset.mp hR₂ h)
            have := congrArg (fun t => t.erase a) heq
            simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
        rw [h1, h2]
        ring
      · rw [Finset.disjoint_left]
        intro R hR1 hR2
        obtain ⟨R', _, rfl⟩ := Finset.mem_image.mp hR2
        exact ha (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R'))

/-- **Polarization identity**: the alternating sum over all subsets `S ⊆ Fin n` of a degree-`n`
homogeneous form evaluated at the indicator of `S` equals the sum of its coefficients over all
permutations `σ : Equiv.Perm (Fin n)`. -/
theorem multiForm_polarize (n : ℕ) (c : (Fin n → Fin n) → ℝ) :
    ∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) *
        multiForm n n c (fun k => if k ∈ S then 1 else 0) =
      ∑ σ : Equiv.Perm (Fin n), c σ := by
  classical
  unfold multiForm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ α : Fin n → Fin n,
      (∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) *
        (c α * ∏ t : Fin n, (if α t ∈ S then (1 : ℝ) else 0))) =
      if Function.Bijective α then c α else 0 := by
    intro α
    set T : Finset (Fin n) := Finset.univ.image α with hT
    have hprod : ∀ S : Finset (Fin n),
        (∏ t : Fin n, (if α t ∈ S then (1 : ℝ) else 0)) = if T ⊆ S then 1 else 0 := by
      intro S
      by_cases hTS : T ⊆ S
      · simp only [hTS, ite_true]
        refine Finset.prod_eq_one fun t _ => ?_
        have hm : α t ∈ S := hTS (Finset.mem_image_of_mem α (Finset.mem_univ t))
        simp [hm]
      · simp only [hTS, ite_false]
        obtain ⟨k, hkT, hkS⟩ := Finset.not_subset.mp hTS
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hkT
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [hkS])
    simp_rw [hprod]
    have hsum : (∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) *
          (c α * if T ⊆ S then (1 : ℝ) else 0)) =
        c α * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => T ⊆ S),
          (-1 : ℝ) ^ (n - S.card) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    rw [hsum]
    set A : Finset (Fin n) := Finset.univ \ T with hA
    have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => T ⊆ S),
          (-1 : ℝ) ^ (n - S.card) =
        ∑ R ∈ A.powerset, (-1 : ℝ) ^ (A.card - R.card) := by
      refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨Finset.mem_univ x, hx.2⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : T ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
        have h2 : T ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro R hR
        have hRA : R ⊆ A := Finset.mem_powerset.mp hR
        refine ⟨R ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxn⟩
          · exact hx
          · exact absurd hx hxn
        · intro hx
          exact ⟨Or.inl hx, (Finset.mem_sdiff.mp (hRA hx)).2⟩
      · intro S hS
        have hTS : T ⊆ S := (Finset.mem_filter.mp hS).2
        have hAcard : A.card = n - T.card := by
          rw [hA, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
            Finset.card_univ, Fintype.card_fin]
        have hScard : (S \ T).card = S.card - T.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS]
        have hTleS : T.card ≤ S.card := Finset.card_le_card hTS
        have hSlen : S.card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ S
        congr 1
        omega
    rw [hbij, sum_powerset_neg_one_pow_sub]
    have hAempty : A = ∅ ↔ Function.Bijective α := by
      rw [hA, Finset.sdiff_eq_empty_iff_subset]
      constructor
      · intro h
        have hsurj : Function.Surjective α := fun k => by
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (h (Finset.mem_univ k))
          exact ⟨t, rfl⟩
        exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      · intro h k _
        obtain ⟨t, rfl⟩ := h.2 k
        exact Finset.mem_image_of_mem α (Finset.mem_univ t)
    by_cases hbi : Function.Bijective α
    · have hAe : A = ∅ := hAempty.mpr hbi
      simp only [hAe, hbi, ite_true, mul_one]
    · have hAne : A ≠ ∅ := mt hAempty.mp hbi
      simp only [hAne, hbi, ite_false, mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (α : Fin n → Fin n) hα =>
      Equiv.ofBijective α (Finset.mem_filter.mp hα).2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro α₁ hα₁ α₂ hα₂ heq
    funext t
    exact congrFun (congrArg DFunLike.coe heq) t
  · intro σ _
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext x; rfl⟩
  · intro α _; rfl

/-- Evaluating `multiForm n r c` at grouped weights `lam k = ∑_{t : α t = k} mu t` yields
`multiForm n n (fun γ => c (α ∘ γ)) mu`. -/
theorem multiForm_comp_sum {n r : ℕ} (c : (Fin n → Fin r) → ℝ) (α : Fin n → Fin r)
    (mu : Fin n → ℝ) :
    multiForm n r c (fun k => ∑ t ∈ Finset.univ.filter (fun t => α t = k), mu t) =
      multiForm n n (fun γ => c (α ∘ γ)) mu := by
  classical
  unfold multiForm
  have hfib : ∀ β : Fin n → Fin r,
      (∏ s : Fin n, ∑ t ∈ Finset.univ.filter (fun t => α t = β s), mu t) =
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin n → Fin n => α ∘ γ = β),
        ∏ s : Fin n, mu (γ s) := by
    intro β
    rw [Finset.prod_sum]
    refine Finset.sum_bij (fun f _ s => f s (Finset.mem_univ s)) ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_pi] at hf
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, funext fun s => ?_⟩
      exact (Finset.mem_filter.mp (hf s (Finset.mem_univ s))).2
    · intro f₁ _ f₂ _ heq
      funext s _
      exact congrFun heq s
    · intro γ hγ
      have hαγ : α ∘ γ = β := (Finset.mem_filter.mp hγ).2
      refine ⟨fun s _ => γ s, Finset.mem_pi.mpr fun s _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hαγ s⟩, rfl⟩
    · intro f _
      exact Finset.prod_attach Finset.univ (fun s => mu (f s (Finset.mem_univ s)))
  simp_rw [hfib, Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : α ∘ p₁.2 = p₁.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
    have h2 : α ∘ p₂.2 = p₂.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
    refine Sigma.ext ?_ (heq_of_eq heq)
    rw [← h1, ← h2, heq]
  · intro γ _
    exact ⟨⟨α ∘ γ, γ⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
      rfl⟩
  · intro p hp
    have h1 : α ∘ p.2 = p.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    rw [h1]

/-- **Uniqueness of symmetric homogeneous forms**: if two symmetric coefficient functions give
the same values for all strictly positive weights `lam > 0`, they are equal. -/
theorem multiForm_coeff_eq_of_eq {n r : ℕ} {c₁ c₂ : (Fin n → Fin r) → ℝ}
    (hs₁ : ∀ α (σ : Equiv.Perm (Fin n)), c₁ (α ∘ σ) = c₁ α)
    (hs₂ : ∀ α (σ : Equiv.Perm (Fin n)), c₂ (α ∘ σ) = c₂ α)
    (heq : ∀ lam : Fin r → ℝ, (∀ k, 0 < lam k) → multiForm n r c₁ lam = multiForm n r c₂ lam) :
    ∀ α : Fin n → Fin r, c₁ α = c₂ α := by
  have heq_nn : ∀ lam : Fin r → ℝ, (∀ k, 0 ≤ lam k) →
      multiForm n r c₁ lam = multiForm n r c₂ lam := by
    intro lam hlam
    have htend : Tendsto (fun m : ℕ => fun k : Fin r => lam k + ((m : ℝ) + 1)⁻¹) atTop (nhds lam) := by
      rw [tendsto_pi_nhds]
      intro k
      have hz : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using tendsto_const_nhds.add hz
    have h1 : Tendsto (fun m : ℕ => multiForm n r c₁ (fun k => lam k + ((m : ℝ) + 1)⁻¹))
        atTop (nhds (multiForm n r c₁ lam)) :=
      ((continuous_multiForm n r c₁).tendsto lam).comp htend
    have h2 : Tendsto (fun m : ℕ => multiForm n r c₂ (fun k => lam k + ((m : ℝ) + 1)⁻¹))
        atTop (nhds (multiForm n r c₂ lam)) :=
      ((continuous_multiForm n r c₂).tendsto lam).comp htend
    have hsame : (fun m : ℕ => multiForm n r c₁ (fun k => lam k + ((m : ℝ) + 1)⁻¹)) =
        (fun m : ℕ => multiForm n r c₂ (fun k => lam k + ((m : ℝ) + 1)⁻¹)) := by
      funext m
      exact heq _ fun k => add_pos_of_nonneg_of_pos (hlam k) (by positivity)
    rw [hsame] at h1
    exact tendsto_nhds_unique h1 h2
  intro α
  have hpol := fun (S : Finset (Fin n)) =>
    heq_nn (fun k => ∑ t ∈ Finset.univ.filter (fun t => α t = k),
      (if t ∈ S then (1 : ℝ) else 0))
      (fun k => Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num)
  have hsum : (∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) *
        multiForm n n (fun γ => c₁ (α ∘ γ)) (fun t => if t ∈ S then 1 else 0)) =
      (∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) *
        multiForm n n (fun γ => c₂ (α ∘ γ)) (fun t => if t ∈ S then 1 else 0)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← multiForm_comp_sum c₁ α, ← multiForm_comp_sum c₂ α, hpol S]
  rw [multiForm_polarize, multiForm_polarize] at hsum
  have h1 : (∑ σ : Equiv.Perm (Fin n), c₁ (α ∘ σ)) = (n.factorial : ℝ) * c₁ α := by
    simp_rw [hs₁ α, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have h2 : (∑ σ : Equiv.Perm (Fin n), c₂ (α ∘ σ)) = (n.factorial : ℝ) * c₂ α := by
    simp_rw [hs₂ α, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [h1, h2] at hsum
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ hfac hsum

end MultiForm

/-! ### Finite Minkowski sums of polytopes -/

section FinsetSum

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- `{0}` is a polytope. -/
theorem isPolytope_zero_singleton : IsPolytope ({(0 : ι → ℝ)} : Set (ι → ℝ)) :=
  ⟨{0}, finite_singleton 0, singleton_nonempty 0, (convexHull_singleton 0).symm⟩

omit [Fintype ι] in
/-- A finite Minkowski sum of polytopes is a polytope. -/
theorem isPolytope_finsetSum {κ : Type*} (s : Finset κ) (P : κ → Set (ι → ℝ))
    (hP : ∀ k ∈ s, IsPolytope (P k)) : IsPolytope (∑ k ∈ s, P k) := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty]
      exact isPolytope_zero_singleton (ι := ι)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := hP a (Finset.mem_insert_self a s)
      have h2 := ih fun k hk => hP k (Finset.mem_insert_of_mem hk)
      simpa using h1.smul_add_smul h2 1 1

/-- A linear map distributes over a finite Minkowski sum of sets. -/
theorem image_finsetSum_linear {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
    [Module ℝ E'] (F : E →ₗ[ℝ] E') {κ : Type*} (s : Finset κ) (P : κ → Set E) :
    F '' (∑ k ∈ s, P k) = ∑ k ∈ s, F '' P k := by
  classical
  induction s using Finset.induction with
  | empty =>
      ext y
      simp only [Finset.sum_empty, Set.mem_image]
      change (∃ x ∈ ({0} : Set E), F x = y) ↔ y ∈ ({0} : Set E')
      simp [eq_comm]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simpa using image_smul_add_smul F 1 1 (P a) (∑ k ∈ s, P k)

/-- `normalFace` of `{0}` is `{0}`. -/
theorem normalFace_zero_singleton (u : ι → ℝ) :
    normalFace ({(0 : ι → ℝ)} : Set (ι → ℝ)) u = {0} := by
  ext x
  simp [normalFace]
  intro hx
  subst hx
  simp

/-- `normalFace` distributes over a finite Minkowski sum with positive scalars. -/
theorem normalFace_finsetSum_smul {κ : Type*} (s : Finset κ) (P : κ → Set (ι → ℝ))
    (lam : κ → ℝ) (hlam : ∀ k ∈ s, 0 < lam k) (u : ι → ℝ) :
    normalFace (∑ k ∈ s, lam k • P k) u = ∑ k ∈ s, lam k • normalFace (P k) u := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact normalFace_zero_singleton u
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : normalFace (lam a • P a + (1 : ℝ) • ∑ k ∈ s, lam k • P k) u =
          lam a • normalFace (P a) u + (1 : ℝ) • normalFace (∑ k ∈ s, lam k • P k) u :=
        normalFace_smul_add_smul (P a) (∑ k ∈ s, lam k • P k) u
          (hlam a (Finset.mem_insert_self a s)) one_pos
      simpa [ih fun k hk => hlam k (Finset.mem_insert_of_mem hk)] using h1

omit [Fintype ι] in
/-- A finite Minkowski sum of nonempty compact sets is compact and nonempty. -/
theorem isCompact_finsetSum {κ : Type*} (s : Finset κ) (P : κ → Set (ι → ℝ))
    (hP : ∀ k ∈ s, IsCompact (P k)) : IsCompact (∑ k ∈ s, P k) := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty]
      exact isCompact_singleton
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hP a (Finset.mem_insert_self a s)).add (ih fun k hk => hP k (Finset.mem_insert_of_mem hk))

omit [Fintype ι] in
theorem nonempty_finsetSum {κ : Type*} (s : Finset κ) (P : κ → Set (ι → ℝ))
    (hP : ∀ k ∈ s, (P k).Nonempty) : (∑ k ∈ s, P k).Nonempty := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp [Set.mem_zero]⟩
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hP a (Finset.mem_insert_self a s)).add (ih fun k hk => hP k (Finset.mem_insert_of_mem hk))

/-- For nonempty compact sets `P k` and `lam k > 0`, `F(∑ lam_k P_k, u) = F(∑ lam_k P_k, v)`
implies `F(P_k, u) = F(P_k, v)` for every `k ∈ s`. -/
theorem normalFace_eq_of_normalFace_finsetSum_smul_eq {κ : Type*} (s : Finset κ)
    (P : κ → Set (ι → ℝ)) (hPc : ∀ k ∈ s, IsCompact (P k)) (hPne : ∀ k ∈ s, (P k).Nonempty)
    (lam : κ → ℝ) (hlam : ∀ k ∈ s, 0 < lam k) {u v : ι → ℝ}
    (h : normalFace (∑ k ∈ s, lam k • P k) u = normalFace (∑ k ∈ s, lam k • P k) v) :
    ∀ k ∈ s, normalFace (P k) u = normalFace (P k) v := by
  classical
  induction s using Finset.induction with
  | empty => intro k hk; simp at hk
  | insert a s ha ih =>
      rw [Finset.sum_insert ha] at h
      have hRestC : IsCompact (∑ k ∈ s, lam k • P k) :=
        isCompact_finsetSum s (fun k => lam k • P k) fun k hk =>
          (hPc k (Finset.mem_insert_of_mem hk)).smul _
      have hRestNe : (∑ k ∈ s, lam k • P k).Nonempty :=
        nonempty_finsetSum s (fun k => lam k • P k) fun k hk =>
          (hPne k (Finset.mem_insert_of_mem hk)).smul_set
      have h' : normalFace (lam a • P a + (1 : ℝ) • ∑ k ∈ s, lam k • P k) u =
          normalFace (lam a • P a + (1 : ℝ) • ∑ k ∈ s, lam k • P k) v := by
        simpa using h
      obtain ⟨h1, h2⟩ := normalFace_eq_of_normalFace_smul_add_smul_eq
        (hPc a (Finset.mem_insert_self a s)) (hPne a (Finset.mem_insert_self a s))
        hRestC hRestNe (hlam a (Finset.mem_insert_self a s)) one_pos h'
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact h1
      · exact ih (fun j hj => hPc j (Finset.mem_insert_of_mem hj))
          (fun j hj => hPne j (Finset.mem_insert_of_mem hj))
          (fun j hj => hlam j (Finset.mem_insert_of_mem hj)) h2 k hks

/-- Support function of a finite Minkowski sum with positive scalars. -/
theorem support_finsetSum_smul {κ : Type*} (s : Finset κ) (P : κ → Set (ι → ℝ))
    (hPc : ∀ k ∈ s, IsCompact (P k)) (hPne : ∀ k ∈ s, (P k).Nonempty)
    (lam : κ → ℝ) (hlam : ∀ k ∈ s, 0 < lam k) (u : ι → ℝ) :
    support (∑ k ∈ s, lam k • P k) u = ∑ k ∈ s, lam k * support (P k) u := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      change support ({(0 : ι → ℝ)} : Set (ι → ℝ)) u = 0
      rw [support_eq_of_isMax (K := ({0} : Set (ι → ℝ))) (z := 0) (Set.mem_singleton 0)
        (fun y hy => by rw [Set.mem_singleton_iff.mp hy])]
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hRestC : IsCompact (∑ k ∈ s, lam k • P k) :=
        isCompact_finsetSum s (fun k => lam k • P k) fun k hk =>
          (hPc k (Finset.mem_insert_of_mem hk)).smul _
      have hRestNe : (∑ k ∈ s, lam k • P k).Nonempty :=
        nonempty_finsetSum s (fun k => lam k • P k) fun k hk =>
          (hPne k (Finset.mem_insert_of_mem hk)).smul_set
      have h1 := support_smul_add_smul (hPc a (Finset.mem_insert_self a s))
        (hPne a (Finset.mem_insert_self a s)) hRestC hRestNe u
        (hlam a (Finset.mem_insert_self a s)) one_pos
      simpa [ih (fun j hj => hPc j (Finset.mem_insert_of_mem hj))
        (fun j hj => hPne j (Finset.mem_insert_of_mem hj))
        (fun j hj => hlam j (Finset.mem_insert_of_mem hj))] using h1

/-- Translating each summand in a finite Minkowski sum translates the whole sum. -/
theorem finsetSum_smul_add_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    {κ : Type*} (s : Finset κ) (lam : κ → ℝ) (P : κ → Set E) (p : κ → E) :
    (∑ k ∈ s, lam k • (P k + {p k})) = (∑ k ∈ s, lam k • P k) + {∑ k ∈ s, lam k • p k} := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      change ({0} : Set E) = ({0} : Set E) + {0}
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih,
        smul_add, Set.smul_set_singleton, add_add_add_comm, Set.singleton_add_singleton]

/-- For a nonempty convex set `K` and nonnegative weights `f k ≥ 0`,
`(∑_{k ∈ s} f k) • K = ∑_{k ∈ s} f k • K`. -/
theorem smul_finsetSum_eq_finsetSum_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) (hKne : K.Nonempty) {κ : Type*} (s : Finset κ) (f : κ → ℝ)
    (hf : ∀ k ∈ s, 0 ≤ f k) :
    (∑ k ∈ s, f k) • K = ∑ k ∈ s, f k • K := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact Set.zero_smul_set hKne
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        hK.add_smul (hf a (Finset.mem_insert_self a s))
          (Finset.sum_nonneg fun k hk => hf k (Finset.mem_insert_of_mem hk)),
        ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

/-- **Continuity of volume under shrinking Minkowski perturbations**: if `K` is compact and `B` is
compact, convex, and contains `0`, then `vol(K + (m + 1)⁻¹ • B) → vol(K)` as `m → ∞`. -/
theorem tendsto_volume_add_inv_smul {n : ℕ} {K B : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hB : IsCompact B) (hBcvx : Convex ℝ B) (hB0 : (0 : Fin n → ℝ) ∈ B) :
    Tendsto (fun m : ℕ => volume (K + (((m : ℝ) + 1)⁻¹) • B)) atTop (nhds (volume K)) := by
  let A : ℕ → Set (Fin n → ℝ) := fun m => K + (((m : ℝ) + 1)⁻¹) • B
  have hanti : Antitone A := by
    intro m₁ m₂ hle
    refine Set.add_subset_add subset_rfl ?_
    rintro _ ⟨b, hb, rfl⟩
    have hpos1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (m₂ : ℝ) + 1 := by positivity
    have hratio : ((m₁ : ℝ) + 1) / ((m₂ : ℝ) + 1) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hpos2).mpr ?_⟩
      exact_mod_cast Nat.add_le_add_right hle 1
    have hmem : (((m₁ : ℝ) + 1) / ((m₂ : ℝ) + 1)) • b ∈ B :=
      hBcvx.smul_mem_of_zero_mem hB0 hb hratio
    refine ⟨_, hmem, ?_⟩
    dsimp only
    rw [smul_smul]
    congr 1
    field_simp
  have hmeas : ∀ m, NullMeasurableSet (A m) volume := fun m =>
    (hK.add (hB.smul _)).measurableSet.nullMeasurableSet
  have hfin : ∃ m, volume (A m) ≠ ⊤ :=
    ⟨0, (hK.add (hB.smul _)).measure_lt_top.ne⟩
  have hinter : ⋂ m : ℕ, A m = K := by
    apply Set.Subset.antisymm
    · intro x hx
      have hmem : ∀ m : ℕ, ∃ y ∈ K, ∃ b ∈ B, y + (((m : ℝ) + 1)⁻¹) • b = x := fun m => by
        obtain ⟨y, hy, _, ⟨b, hb, rfl⟩, hyx⟩ := Set.mem_iInter.mp hx m
        exact ⟨y, hy, b, hb, hyx⟩
      choose y hyK b hbB hyb using hmem
      obtain ⟨R, hR⟩ := hB.isBounded.subset_closedBall (0 : Fin n → ℝ)
      have hb_norm : ∀ m, ‖b m‖ ≤ R := fun m => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR (hbB m)
      have hR0 : 0 ≤ R := (norm_nonneg (b 0)).trans (hb_norm 0)
      have htend : Tendsto y atTop (nhds x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (R / ε)
        refine ⟨N, fun m hm => ?_⟩
        rw [dist_eq_norm, show y m - x = -((((m : ℝ) + 1)⁻¹) • b m) by
          rw [← hyb m]; abel, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)]
        have hm' : (R / ε) < (m : ℝ) + 1 := by
          have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
          linarith
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        calc ((m : ℝ) + 1)⁻¹ * ‖b m‖ ≤ ((m : ℝ) + 1)⁻¹ * R :=
              mul_le_mul_of_nonneg_left (hb_norm m) (by positivity)
          _ = R / ((m : ℝ) + 1) := by ring
          _ < ε := by
              rw [div_lt_iff₀ hpos]
              have := (div_lt_iff₀ hε).mp hm'
              linarith
      exact hK.isClosed.mem_of_tendsto htend (Eventually.of_forall hyK)
    · intro x hx
      refine Set.mem_iInter.mpr fun m => ?_
      refine ⟨x, hx, 0, ⟨0, hB0, smul_zero _⟩, add_zero x⟩
  have htend := tendsto_measure_iInter_atTop hmeas hanti hfin
  rw [hinter] at htend
  exact htend

end FinsetSum

/-! ### Minkowski's theorem for `r` polytopes -/

section MultiMinkowski

/-- **The induction step of Minkowski's theorem for `r` centered polytopes**. -/
theorem minkowski_succ_of_centered_multi {m r : ℕ} [Nonempty (Fin r)]
    (ih : ∀ P : Fin r → Set (Fin m → ℝ), (∀ k, IsPolytope (P k)) →
      ∃ c : (Fin m → Fin r) → ℝ, (∀ α, 0 ≤ c α) ∧
        ∀ lam : Fin r → ℝ, (∀ k, 0 < lam k) →
          volume (∑ k : Fin r, lam k • P k) = ENNReal.ofReal (multiForm m r c lam))
    {P : Fin r → Set (Fin (m + 1) → ℝ)} (hP : ∀ k, IsPolytope (P k))
    (hP0 : ∀ k, (0 : Fin (m + 1) → ℝ) ∈ P k) {c : ℝ} (hc : 0 < c)
    (hPc : ∀ k, ∀ x ∈ P k, -(c • x) ∈ P k) :
    ∃ coeff : (Fin (m + 1) → Fin r) → ℝ, (∀ α, 0 ≤ coeff α) ∧
      ∀ lam : Fin r → ℝ, (∀ k, 0 < lam k) →
        volume (∑ k : Fin r, lam k • P k) = ENNReal.ofReal (multiForm (m + 1) r coeff lam) := by
  classical
  by_cases hspan : Submodule.span ℝ (⋃ k : Fin r, P k) = ⊤
  swap
  · refine ⟨0, fun _ => le_rfl, fun lam _ => ?_⟩
    rw [multiForm_zero, ENNReal.ofReal_zero]
    have hsub : (∑ k : Fin r, lam k • P k) ⊆
        (Submodule.span ℝ (⋃ k : Fin r, P k) : Set (Fin (m + 1) → ℝ)) := by
      have haux : ∀ s : Finset (Fin r), (∑ k ∈ s, lam k • P k) ⊆
          (Submodule.span ℝ (⋃ k : Fin r, P k) : Set (Fin (m + 1) → ℝ)) := by
        intro s
        induction s using Finset.induction with
        | empty =>
            intro x hx
            have hx0 : x = 0 := by simpa using hx
            subst hx0
            exact Submodule.zero_mem _
        | insert a s ha ihs =>
            rw [Finset.sum_insert ha]
            rintro _ ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
            exact add_mem (Submodule.smul_mem _ (lam a)
              (Submodule.subset_span (Set.mem_iUnion.mpr ⟨a, hx⟩))) (ihs hy)
      exact haux Finset.univ
    exact measure_mono_null hsub (Measure.addHaar_submodule volume _ hspan)
  -- coordinate choice and IH on projected faces
  have hjex : ∀ u : Fin (m + 1) → ℝ, u ≠ 0 → ∃ j, u j ≠ 0 := fun u hu => Function.ne_iff.mp hu
  choose! j hj using hjex
  have hπ : ∀ (u : Fin (m + 1) → ℝ) (k : Fin r),
      IsPolytope (Fin.removeNth (j u) '' normalFace (P k) u) := fun u k =>
    (isPolytope_normalFace (hP k) u).image (LinearMap.funLeft ℝ ℝ (j u).succAbove)
  choose W hW0 hW using fun u => ih (fun k => Fin.removeNth (j u) '' normalFace (P k) u) (hπ u)
  -- finite set of representative directions `U`, one per face tuple
  set tupleF : (Fin (m + 1) → ℝ) → (Fin r → Set (Fin (m + 1) → ℝ)) :=
    fun v k => normalFace (P k) v with htupleF
  have hT : (tupleF '' {v | v ≠ 0}).Finite := by
    refine (Set.Finite.pi fun k : Fin r => finite_range_normalFace (hP k)).subset ?_
    rintro _ ⟨v, -, rfl⟩ k _
    exact ⟨v, rfl⟩
  set rep := Function.invFunOn tupleF {v | v ≠ 0} with hrep
  have hrep_mem : ∀ φ ∈ tupleF '' {v | v ≠ 0}, rep φ ≠ 0 ∧ tupleF (rep φ) = φ := fun φ hφ =>
    ⟨Function.invFunOn_mem hφ, Function.invFunOn_eq hφ⟩
  set U : Finset (Fin (m + 1) → ℝ) := hT.toFinset.image rep with hU_def
  have hU : ∀ u ∈ U, u ≠ 0 ∧ ∃ φ ∈ tupleF '' {v | v ≠ 0}, rep φ = u := by
    intro u hu
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hu
    have hφ' := hT.mem_toFinset.mp hφ
    exact ⟨(hrep_mem φ hφ').1, φ, hφ', rfl⟩
  have hκ : ∀ u ∈ U, 0 < pyramidConst u (j u) := fun u hu => pyramidConst_pos (hj u (hU u hu).1)
  have hα : ∀ u k, 0 ≤ support (P k) u := fun u k => support_nonneg_of_zero_mem (hP0 k) u
  refine ⟨fun α => ∑ u ∈ U, pyramidConst u (j u) *
      multiLift (fun k => support (P k) u) (W u) α,
    fun α => Finset.sum_nonneg fun u hu =>
      mul_nonneg (hκ u hu).le (multiLift_nonneg (hα u) (hW0 u) α),
    fun lam hlam => ?_⟩
  set Q : Set (Fin (m + 1) → ℝ) := ∑ k : Fin r, lam k • P k with hQ_def
  have hQpoly : IsPolytope Q := isPolytope_finsetSum Finset.univ _ fun k _ => (hP k).smul (lam k)
  obtain ⟨-, hQcpt, hQcvx⟩ := hQpoly.isConvexBody
  have hQ0 : (0 : Fin (m + 1) → ℝ) ∈ Q := by
    have haux : ∀ s : Finset (Fin r), (0 : Fin (m + 1) → ℝ) ∈ ∑ k ∈ s, lam k • P k := by
      intro s
      induction s using Finset.induction with
      | empty => simp [Set.mem_zero]
      | insert a s ha ihs =>
          rw [Finset.sum_insert ha]
          exact ⟨0, ⟨0, hP0 a, smul_zero _⟩, 0, ihs, add_zero 0⟩
    exact haux Finset.univ
  have hQc : ∀ z ∈ Q, -(c • z) ∈ Q := by
    have haux : ∀ s : Finset (Fin r), ∀ z ∈ ∑ k ∈ s, lam k • P k,
        -(c • z) ∈ ∑ k ∈ s, lam k • P k := by
      intro s
      induction s using Finset.induction with
      | empty =>
          intro z hz
          have hz0 : z = 0 := by simpa using hz
          subst hz0
          simp [Set.mem_zero]
      | insert a s ha ihs =>
          rw [Finset.sum_insert ha]
          rintro _ ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
          have hmem := add_mem_add
            (smul_mem_smul_set (a := lam a) (hPc a x hx)) (ihs y hy)
          convert hmem using 1
          rw [smul_add, smul_neg, smul_comm c (lam a), neg_add]
    exact haux Finset.univ
  have hQspan : Submodule.span ℝ Q = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    intro x hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    have hmem : lam k • x ∈ Q := by
      rw [hQ_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have h0rest : (0 : Fin (m + 1) → ℝ) ∈ ∑ i ∈ Finset.univ.erase k, lam i • P i := by
        have haux : ∀ s : Finset (Fin r), (0 : Fin (m + 1) → ℝ) ∈ ∑ i ∈ s, lam i • P i := by
          intro s
          induction s using Finset.induction with
          | empty => simp [Set.mem_zero]
          | insert a s ha ihs =>
              rw [Finset.sum_insert ha]
              exact ⟨0, ⟨0, hP0 a, smul_zero _⟩, 0, ihs, add_zero 0⟩
        exact haux _
      exact ⟨lam k • x, ⟨x, hxk, rfl⟩, 0, h0rest, add_zero _⟩
    have hsm := Submodule.smul_mem (Submodule.span ℝ Q) (lam k)⁻¹ (Submodule.subset_span hmem)
    rwa [smul_smul, inv_mul_cancel₀ (hlam k).ne', one_smul] at hsm
  have hQ0int : (0 : Fin (m + 1) → ℝ) ∈ interior Q :=
    zero_mem_interior_of_neg_smul_mem hQcvx (interior_nonempty_of_span_eq_top hQcvx hQ0 hQspan)
      hc hQc
  have hFQ : ∀ u, normalFace Q u = ∑ k : Fin r, lam k • normalFace (P k) u := fun u =>
    normalFace_finsetSum_smul Finset.univ P lam (fun k _ => hlam k) u
  have hcov : ∀ v : Fin (m + 1) → ℝ, v ≠ 0 →
      ∃ u ∈ U, normalFace Q v = normalFace Q u := by
    intro v hv
    have hφ : tupleF v ∈ tupleF '' {v | v ≠ 0} := ⟨v, hv, rfl⟩
    refine ⟨rep (tupleF v), Finset.mem_image.mpr ⟨tupleF v, hT.mem_toFinset.mpr hφ, rfl⟩, ?_⟩
    have h := (hrep_mem _ hφ).2
    rw [hFQ, hFQ]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : normalFace (P k) (rep (tupleF v)) = normalFace (P k) v := congrFun h k
    rw [hk]
  have hinj : Set.InjOn (normalFace Q) U := by
    intro u hu u' hu' huu
    obtain ⟨-, φ, hφ, rfl⟩ := hU u (Finset.mem_coe.mp hu)
    obtain ⟨-, φ', hφ', rfl⟩ := hU u' (Finset.mem_coe.mp hu')
    have hfaces := normalFace_eq_of_normalFace_finsetSum_smul_eq Finset.univ P
      (fun k _ => (hP k).isConvexBody.2.1) (fun k _ => (hP k).isConvexBody.1)
      lam (fun k _ => hlam k) huu
    have hφφ : φ = φ' := by
      rw [← (hrep_mem φ hφ).2, ← (hrep_mem φ' hφ').2]
      funext k
      exact hfaces k (Finset.mem_univ k)
    rw [hφφ]
  have hterm : ∀ u ∈ U, volume (pyramid (normalFace Q u)) =
      ENNReal.ofReal (pyramidConst u (j u) *
        multiForm (m + 1) r (multiLift (fun k => support (P k) u) (W u)) lam) := by
    intro u hu
    have hu0 := (hU u hu).1
    have hsupp : support Q u = ∑ k : Fin r, lam k * support (P k) u :=
      support_finsetSum_smul Finset.univ P (fun k _ => (hP k).isConvexBody.2.1)
        (fun k _ => (hP k).isConvexBody.1) lam (fun k _ => hlam k) u
    have hval : ∀ z ∈ normalFace Q u, u ⬝ᵥ z = ∑ k : Fin r, lam k * support (P k) u := fun z hz => by
      rw [← hsupp]
      exact support_eq_of_mem_normalFace hz
    have hcpos : 0 < ∑ k : Fin r, lam k * support (P k) u := by
      rw [← hsupp]
      exact support_pos_of_mem_interior hQcpt hQpoly.isConvexBody.1 hQ0int hu0
    have hproj : Fin.removeNth (j u) '' normalFace Q u =
        ∑ k : Fin r, lam k • (Fin.removeNth (j u) '' normalFace (P k) u) := by
      rw [hFQ]
      change (LinearMap.funLeft ℝ ℝ (j u).succAbove) '' _ = _
      rw [image_finsetSum_linear]
      refine Finset.sum_congr rfl fun k _ => ?_
      ext y
      simp only [Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, (map_smul (LinearMap.funLeft ℝ ℝ (j u).succAbove) (lam k) x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨lam k • x, ⟨x, hx, rfl⟩, map_smul (LinearMap.funLeft ℝ ℝ (j u).succAbove) (lam k) x⟩
    rw [volume_pyramid (hj u hu0) (isCompact_normalFace hQcpt u) hcpos hval, hproj,
      hW u lam hlam, ← ENNReal.ofReal_mul (mul_nonneg (hκ u hu).le hcpos.le), mul_assoc,
      mul_multiForm]
  rw [volume_eq_sum_volume_pyramid hQcpt hQcvx hQ0int U (fun u hu => (hU u hu).1) hcov hinj,
    Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg (fun u hu => mul_nonneg (hκ u hu).le
      (multiForm_nonneg (multiLift_nonneg (hα u) (hW0 u)) fun k => (hlam k).le)),
    multiForm_sum]
  congr 1
  exact Finset.sum_congr rfl fun u _ => (multiForm_const_mul (m + 1) r _ _ lam).symm

/-- **Minkowski's theorem for `r` polytopes** ([CP22, Thm 6.1], for positive weights): for
polytopes `P_1, …, P_r ⊂ ℝⁿ` there exist nonnegative coefficients `c : (Fin n → Fin r) → ℝ`
with `vol(∑_k λ_k P_k) = ∑_{α : Fin n → Fin r} c α ∏_t λ_{α t}` for all `λ_k > 0`. -/
theorem minkowski_volume_finsetSum_smul (n r : ℕ) (P : Fin r → Set (Fin n → ℝ))
    (hP : ∀ k, IsPolytope (P k)) :
    ∃ coeff : (Fin n → Fin r) → ℝ, (∀ α, 0 ≤ coeff α) ∧
      ∀ lam : Fin r → ℝ, (∀ k, 0 < lam k) →
        volume (∑ k : Fin r, lam k • P k) = ENNReal.ofReal (multiForm n r coeff lam) := by
  classical
  induction n with
  | zero =>
      refine ⟨fun _ => 1, fun _ => zero_le_one, fun lam _ => ?_⟩
      have hne : (∑ k : Fin r, lam k • P k).Nonempty :=
        nonempty_finsetSum Finset.univ _ fun k _ => (hP k).isConvexBody.1.smul_set
      obtain ⟨x, hx⟩ := hne
      have huniv : (∑ k : Fin r, lam k • P k) = univ :=
        eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
      rw [huniv]
      simp [multiForm, volume_pi]
  | succ m ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · refine ⟨0, fun _ => le_rfl, fun lam _ => ?_⟩
        rw [multiForm_zero, ENNReal.ofReal_zero]
        have hzero : (∑ k : Fin 0, lam k • P k) = {(0 : Fin (m + 1) → ℝ)} := rfl
        rw [hzero, measure_singleton]
      · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
        choose p hp cP hcP hreflP using fun k => (hP k).exists_smul_sub_smul_mem
        set P' : Fin r → Set (Fin (m + 1) → ℝ) := fun k => P k + {-p k} with hP'_def
        have hP' : ∀ k, IsPolytope (P' k) := fun k => (hP k).add_singleton (-p k)
        have hP'0 : ∀ k, (0 : Fin (m + 1) → ℝ) ∈ P' k := fun k =>
          ⟨p k, hp k, -p k, rfl, add_neg_cancel (p k)⟩
        have hne_c : (Finset.univ.image cP).Nonempty := Finset.univ_nonempty.image cP
        set c := (Finset.univ.image cP).min' hne_c with hc_def
        have hc : 0 < c := (Finset.lt_min'_iff _ hne_c).mpr fun r hr => by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
          exact hcP k
        have hcle : ∀ k, c ≤ cP k := fun k =>
          Finset.min'_le _ _ (Finset.mem_image_of_mem cP (Finset.mem_univ k))
        have hP'c : ∀ k, ∀ x ∈ P' k, -(c • x) ∈ P' k := fun k x hx => by
          refine neg_smul_mem_of_le (hP' k).isConvexBody.2.2 (hP'0 k) (hcP k) hc.le (hcle k) ?_ hx
          rintro _ ⟨y, hy, _, rfl, rfl⟩
          refine ⟨(1 + cP k) • p k - cP k • y, hreflP k y hy, -p k, rfl, ?_⟩
          ext i
          simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        obtain ⟨coeff, hcoeff0, hcoeff⟩ := minkowski_succ_of_centered_multi ih hP' hP'0 hc hP'c
        refine ⟨coeff, hcoeff0, fun lam hlam => ?_⟩
        have h := hcoeff lam hlam
        rw [hP'_def, finsetSum_smul_add_singleton, volume_add_singleton] at h
        exact h

/-- Extension of `minkowski_volume_finsetSum_smul` to all nonnegative weights `λ_k ≥ 0`, by
monotone decreasing intersection (`tendsto_volume_add_inv_smul`). -/
theorem minkowski_volume_finsetSum_smul_nonneg {n r : ℕ} {P : Fin r → Set (Fin n → ℝ)}
    (hP : ∀ k, IsPolytope (P k)) {coeff : (Fin n → Fin r) → ℝ}
    (hcoeff : ∀ lam : Fin r → ℝ, (∀ k, 0 < lam k) →
      volume (∑ k : Fin r, lam k • P k) = ENNReal.ofReal (multiForm n r coeff lam)) :
    ∀ lam : Fin r → ℝ, (∀ k, 0 ≤ lam k) →
      volume (∑ k : Fin r, lam k • P k) = ENNReal.ofReal (multiForm n r coeff lam) := by
  intro lam hlam
  -- translate each polytope so `0 ∈ P' k`
  choose p hp using fun k => (hP k).isConvexBody.1
  set P' : Fin r → Set (Fin n → ℝ) := fun k => P k + {-p k} with hP'_def
  have hP' : ∀ k, IsPolytope (P' k) := fun k => (hP k).add_singleton (-p k)
  have hP'0 : ∀ k, (0 : Fin n → ℝ) ∈ P' k := fun k =>
    ⟨p k, hp k, -p k, rfl, add_neg_cancel (p k)⟩
  have hvol_eq : ∀ mu : Fin r → ℝ,
      volume (∑ k : Fin r, mu k • P' k) = volume (∑ k : Fin r, mu k • P k) := fun mu => by
    rw [hP'_def, finsetSum_smul_add_singleton, volume_add_singleton]
  rw [← hvol_eq lam]
  set K : Set (Fin n → ℝ) := ∑ k : Fin r, lam k • P' k with hK_def
  set B : Set (Fin n → ℝ) := ∑ k : Fin r, P' k with hB_def
  have hK : IsCompact K :=
    isCompact_finsetSum Finset.univ _ fun k _ => (hP' k).isConvexBody.2.1.smul _
  have hBpoly : IsPolytope B := isPolytope_finsetSum Finset.univ P' fun k _ => hP' k
  have hB : IsCompact B := hBpoly.isConvexBody.2.1
  have hBcvx : Convex ℝ B := hBpoly.isConvexBody.2.2
  have hB0 : (0 : Fin n → ℝ) ∈ B := by
    have haux : ∀ s : Finset (Fin r), (0 : Fin n → ℝ) ∈ ∑ k ∈ s, P' k := by
      intro s
      induction s using Finset.induction with
      | empty => simp [Set.mem_zero]
      | insert a s ha ihs =>
          rw [Finset.sum_insert ha]
          exact ⟨0, hP'0 a, 0, ihs, add_zero 0⟩
    exact haux Finset.univ
  have hLHS := tendsto_volume_add_inv_smul hK hB hBcvx hB0
  have hsum_eq : ∀ m : ℕ, K + (((m : ℝ) + 1)⁻¹) • B =
      ∑ k : Fin r, (lam k + ((m : ℝ) + 1)⁻¹) • P' k := fun m => by
    have hsmB : (((m : ℝ) + 1)⁻¹) • B = ∑ k : Fin r, (((m : ℝ) + 1)⁻¹) • P' k := by
      rw [hB_def]
      have haux : ∀ s : Finset (Fin r),
          (((m : ℝ) + 1)⁻¹) • ∑ k ∈ s, P' k = ∑ k ∈ s, (((m : ℝ) + 1)⁻¹) • P' k := by
        intro s
        induction s using Finset.induction with
        | empty =>
            simp only [Finset.sum_empty]
            change (((m : ℝ) + 1)⁻¹) • ({0} : Set (Fin n → ℝ)) = {0}
            simp [Set.smul_set_singleton]
        | insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, smul_add, ihs]
      exact haux Finset.univ
    rw [hK_def, hsmB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact ((hP' k).isConvexBody.2.2.add_smul (hlam k) (by positivity)).symm
  have hRHS : Tendsto (fun m : ℕ =>
        ENNReal.ofReal (multiForm n r coeff (fun k => lam k + ((m : ℝ) + 1)⁻¹)))
      atTop (nhds (ENNReal.ofReal (multiForm n r coeff lam))) := by
    have htend : Tendsto (fun m : ℕ => fun k : Fin r => lam k + ((m : ℝ) + 1)⁻¹)
        atTop (nhds lam) := by
      rw [tendsto_pi_nhds]
      intro k
      have hz : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using tendsto_const_nhds.add hz
    exact (ENNReal.continuous_ofReal.comp (continuous_multiForm n r coeff)).tendsto lam |>.comp htend
  have hmatch : (fun m : ℕ => volume (K + (((m : ℝ) + 1)⁻¹) • B)) =
      (fun m : ℕ => ENNReal.ofReal (multiForm n r coeff (fun k => lam k + ((m : ℝ) + 1)⁻¹))) := by
    funext m
    rw [hsum_eq m, hvol_eq, hcoeff _ fun k => add_pos_of_nonneg_of_pos (hlam k) (by positivity)]
  rw [hmatch] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

end MultiMinkowski

/-! ### Multi-polytope mixed volume by polarization -/

section MultiMixedVolume

/-- **The multi-polytope mixed volume** `V(P_1, …, P_n)` for `P : Fin n → Set (Fin n → ℝ)`,
defined by polarization:
`(1 / n!) ∑_{S ⊆ Fin n} (-1)^{n - |S|} vol(∑_{k ∈ S} P_k)`. -/
noncomputable def multiMixedVolume {n : ℕ} (P : Fin n → Set (Fin n → ℝ)) : ℝ :=
  (∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) *
    (volume (∑ k ∈ S, P k)).toReal) / (n.factorial : ℝ)

/-- In dimension `0`, the empty mixed volume is `1`. -/
theorem multiMixedVolume_zero_dim (P : Fin 0 → Set (Fin 0 → ℝ)) :
    multiMixedVolume P = 1 := by
  unfold multiMixedVolume
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  have h0 : (0 : Set (Fin 0 → ℝ)) = univ :=
    eq_univ_of_forall fun y => Subsingleton.elim 0 y ▸ rfl
  rw [huniv, Finset.sum_singleton]
  simp [h0, volume_pi]

/-- **Symmetry of `multiMixedVolume`**: permuting the `n` arguments leaves it unchanged. -/
theorem multiMixedVolume_comp_equiv {n : ℕ} (P : Fin n → Set (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) :
    multiMixedVolume (P ∘ σ) = multiMixedVolume P := by
  unfold multiMixedVolume
  congr 1
  let e : Finset (Fin n) ≃ Finset (Fin n) := Equiv.finsetCongr σ
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hcard : (e.symm S).card = S.card := Finset.card_map σ.symm.toEmbedding
  have hsum : (∑ k ∈ e.symm S, (P ∘ σ) k) = ∑ k ∈ S, P k := by
    change (∑ k ∈ S.map σ.symm.toEmbedding, (P ∘ σ) k) = _
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hcard, hsum]

/-- **Translation invariance of `multiMixedVolume`**: translating each polytope leaves
`V(P_1, …, P_n)` unchanged. -/
theorem multiMixedVolume_add_singleton {n : ℕ} (P : Fin n → Set (Fin n → ℝ))
    (p : Fin n → Fin n → ℝ) :
    multiMixedVolume (fun k => P k + {p k}) = multiMixedVolume P := by
  unfold multiMixedVolume
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  have htr : (∑ k ∈ S, (P k + {p k})) = (∑ k ∈ S, P k) + {∑ k ∈ S, p k} := by
    simpa using finsetSum_smul_add_singleton S (fun _ => (1 : ℝ)) P p
  rw [htr, volume_add_singleton]

/-- **Linear isomorphism scaling**: `V(F P_1, …, F P_n) = |det F| · V(P_1, …, P_n)`. -/
theorem multiMixedVolume_image {n : ℕ} (F : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (P : Fin n → Set (Fin n → ℝ)) :
    multiMixedVolume (fun k => F '' P k) =
      |LinearMap.det (F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| * multiMixedVolume P := by
  unfold multiMixedVolume
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  have himg : (∑ k ∈ S, F '' P k) =
      (F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) '' (∑ k ∈ S, P k) :=
    (image_finsetSum_linear (F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) S P).symm
  rw [himg, Measure.addHaar_image_linearMap volume _ _, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  ring

/-- For any symmetric nonnegative Minkowski coefficients `c` of polytopes `P_1, …, P_r`,
`c α = multiMixedVolume (P ∘ α)` for every `α : Fin n → Fin r`. -/
theorem multiMixedVolume_eq_symm_coeff {n r : ℕ} {P : Fin r → Set (Fin n → ℝ)}
    (hP : ∀ k, IsPolytope (P k)) {c : (Fin n → Fin r) → ℝ}
    (hc0 : ∀ α, 0 ≤ c α)
    (hcs : ∀ α (σ : Equiv.Perm (Fin n)), c (α ∘ σ) = c α)
    (hc : ∀ lam : Fin r → ℝ, (∀ k, 0 < lam k) →
      volume (∑ k : Fin r, lam k • P k) = ENNReal.ofReal (multiForm n r c lam))
    (α : Fin n → Fin r) :
    multiMixedVolume (P ∘ α) = c α := by
  classical
  have hc_nn := minkowski_volume_finsetSum_smul_nonneg hP hc
  have hS : ∀ S : Finset (Fin n),
      (volume (∑ t ∈ S, (P ∘ α) t)).toReal =
        multiForm n n (fun γ => c (α ∘ γ)) (fun t => if t ∈ S then 1 else 0) := by
    intro S
    have h1 : (∑ t ∈ S, (P ∘ α) t) =
        ∑ t : Fin n, (if t ∈ S then (1 : ℝ) else 0) • P (α t) := by
      have hite : ∀ t : Fin n,
          (if t ∈ S then (1 : ℝ) else 0) • P (α t) = if t ∈ S then P (α t) else 0 := fun t => by
        split_ifs
        · exact one_smul ℝ _
        · exact Set.zero_smul_set (hP (α t)).isConvexBody.1
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
      rfl
    have h2 : (∑ t : Fin n, (if t ∈ S then (1 : ℝ) else 0) • P (α t)) =
        ∑ k : Fin r, (∑ t ∈ Finset.univ.filter (fun t => α t = k),
          (if t ∈ S then (1 : ℝ) else 0)) • P k := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := α) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hconv := smul_finsetSum_eq_finsetSum_smul (hP k).isConvexBody.2.2
        (hP k).isConvexBody.1 (Finset.univ.filter fun t => α t = k)
        (fun t => if t ∈ S then (1 : ℝ) else 0)
        (fun t _ => by split_ifs <;> norm_num)
      rw [hconv]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [(Finset.mem_filter.mp ht).2]
    rw [h1, h2, hc_nn _ (fun k => Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num),
      ENNReal.toReal_ofReal (multiForm_nonneg hc0 fun k =>
        Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num),
      multiForm_comp_sum c α]
  unfold multiMixedVolume
  simp_rw [hS]
  rw [multiForm_polarize]
  simp_rw [hcs α, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- **Nonnegativity of `multiMixedVolume`**: for polytopes `P_1, …, P_n ⊂ ℝⁿ`,
`0 ≤ V(P_1, …, P_n)`. -/
theorem multiMixedVolume_nonneg {n : ℕ} {P : Fin n → Set (Fin n → ℝ)}
    (hP : ∀ k, IsPolytope (P k)) : 0 ≤ multiMixedVolume P := by
  obtain ⟨c, hc0, hc⟩ := minkowski_volume_finsetSum_smul n n P hP
  have hs0 := multiSymm_nonneg hc0
  have hss := multiSymm_comp_equiv c
  have hsc : ∀ lam : Fin n → ℝ, (∀ k, 0 < lam k) →
      volume (∑ k : Fin n, lam k • P k) = ENNReal.ofReal (multiForm n n (multiSymm c) lam) :=
    fun lam hlam => by rw [multiForm_multiSymm]; exact hc lam hlam
  have heq := multiMixedVolume_eq_symm_coeff hP hs0 hss hsc id
  rw [show P ∘ id = P from rfl] at heq
  rw [heq]
  exact hs0 id

/-- **Minkowski's theorem ([CP22, Thm 6.1]) for `r` polytopes with `multiMixedVolume`**:
for polytopes `P_1, …, P_r ⊂ ℝⁿ` and all nonnegative scalars `λ_1, …, λ_r ≥ 0`,
`vol(∑_k λ_k P_k) = ∑_{α : Fin n → Fin r} V(P_{α 1}, …, P_{α n}) ∏_t λ_{α t}`. -/
theorem volume_finsetSum_smul_eq_multiMixedVolume {n r : ℕ} {P : Fin r → Set (Fin n → ℝ)}
    (hP : ∀ k, IsPolytope (P k)) {lam : Fin r → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    volume (∑ k : Fin r, lam k • P k) =
      ENNReal.ofReal (multiForm n r (fun α => multiMixedVolume (P ∘ α)) lam) := by
  obtain ⟨c, hc0, hc⟩ := minkowski_volume_finsetSum_smul n r P hP
  have hs0 := multiSymm_nonneg hc0
  have hss := multiSymm_comp_equiv c
  have hsc : ∀ mu : Fin r → ℝ, (∀ k, 0 < mu k) →
      volume (∑ k : Fin r, mu k • P k) = ENNReal.ofReal (multiForm n r (multiSymm c) mu) :=
    fun mu hmu => by rw [multiForm_multiSymm]; exact hc mu hmu
  have hcoeff : ∀ α : Fin n → Fin r, multiMixedVolume (P ∘ α) = multiSymm c α :=
    multiMixedVolume_eq_symm_coeff hP hs0 hss hsc
  have hnn := minkowski_volume_finsetSum_smul_nonneg hP hsc lam hlam
  rw [hnn]
  congr 1
  unfold multiForm
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [hcoeff α]

/-- **`V(K, …, K) = vol(K)`** ([CP22, §6.1]) for any polytope `K ⊂ ℝⁿ`. -/
theorem multiMixedVolume_const {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsPolytope K) :
    multiMixedVolume (fun _ : Fin n => K) = (volume K).toReal := by
  have h := volume_finsetSum_smul_eq_multiMixedVolume (n := n) (r := 1)
    (P := fun _ => K) (fun _ => hK) (lam := fun _ => 1) (fun _ => zero_le_one)
  have hsum : (∑ k : Fin 1, (1 : ℝ) • K) = K := by simp
  have hform : multiForm n 1 (fun α => multiMixedVolume ((fun _ : Fin 1 => K) ∘ α)) (fun _ => 1) =
      multiMixedVolume (fun _ : Fin n => K) := by
    unfold multiForm
    have huniv : (Finset.univ : Finset (Fin n → Fin 1)) = {fun _ => 0} := by
      ext α; simp [Subsingleton.elim α (fun _ => 0)]
    rw [huniv, Finset.sum_singleton]
    simp
    rfl
  rw [hsum, hform] at h
  have hnn : 0 ≤ multiMixedVolume (fun _ : Fin n => K) :=
    multiMixedVolume_nonneg fun _ => hK
  rw [h, ENNReal.toReal_ofReal hnn]

/-- **Multilinearity of `multiMixedVolume`** ([CP22, §6.1]) in the first slot (and hence in every
slot by `multiMixedVolume_comp_equiv`): for `a, b ≥ 0` and polytopes `A, B, Q_1, …, Q_m ⊂ ℝ^{m+1}`,
`V(a A + b B, Q_1, …, Q_m) = a V(A, Q_1, …, Q_m) + b V(B, Q_1, …, Q_m)`. -/
theorem multiMixedVolume_cons_smul_add_smul {m : ℕ} {A B : Set (Fin (m + 1) → ℝ)}
    {Q : Fin m → Set (Fin (m + 1) → ℝ)} (hA : IsPolytope A) (hB : IsPolytope B)
    (hQ : ∀ k, IsPolytope (Q k)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    multiMixedVolume (Fin.cons (a • A + b • B) Q) =
      a * multiMixedVolume (Fin.cons A Q) + b * multiMixedVolume (Fin.cons B Q) := by
  classical
  -- consider the `(m + 2)`-tuple `R = (A, B, Q_0, …, Q_{m-1})`
  let R : Fin (m + 2) → Set (Fin (m + 1) → ℝ) := Fin.cons A (Fin.cons B Q)
  have hR : ∀ k, IsPolytope (R k) := fun k => by
    refine Fin.cases hA (fun j => Fin.cases hB hQ j) k
  let P : Fin (m + 1) → Set (Fin (m + 1) → ℝ) := Fin.cons (a • A + b • B) Q
  have hP : ∀ k, IsPolytope (P k) := fun k => by
    refine Fin.cases (hA.smul_add_smul hB a b) hQ k
  -- for any `mu : Fin (m + 1) → ℝ` with `mu ≥ 0`, compare `vol(∑ mu_k P_k)` using `R`
  let mapLam : (Fin (m + 1) → ℝ) → (Fin (m + 2) → ℝ) :=
    fun mu => Fin.cons (mu 0 * a) (Fin.cons (mu 0 * b) (fun t => mu t.succ))
  have hvol_eq : ∀ mu : Fin (m + 1) → ℝ, (∀ t, 0 ≤ mu t) →
      multiForm (m + 1) (m + 1) (fun α => multiMixedVolume (P ∘ α)) mu =
        multiForm (m + 1) (m + 2) (fun β => multiMixedVolume (R ∘ β)) (mapLam mu) := by
    intro mu hmu
    have hset : (∑ t : Fin (m + 1), mu t • P t) = ∑ k : Fin (m + 2), mapLam mu k • R k := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [P, R, mapLam, Fin.cons_zero, Fin.cons_succ]
      rw [smul_add, smul_smul, smul_smul, add_assoc]
    have hmap_nn : ∀ k : Fin (m + 2), 0 ≤ mapLam mu k := fun k => by
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun t => ?_) j) k
      · simpa [mapLam] using mul_nonneg (hmu 0) ha
      · simpa [mapLam] using mul_nonneg (hmu 0) hb
      · simpa [mapLam] using hmu t.succ
    have h1 := volume_finsetSum_smul_eq_multiMixedVolume hP hmu
    have h2 := volume_finsetSum_smul_eq_multiMixedVolume hR hmap_nn
    rw [hset, h2] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (multiForm_nonneg (fun α => multiMixedVolume_nonneg fun t => hP (α t)) hmu)
      (multiForm_nonneg (fun β => multiMixedVolume_nonneg fun t => hR (β t)) hmap_nn)).mp h1.symm
  -- rewrite the RHS as a `multiForm (m + 1) (m + 1)` in `mu`
  let liftIdx : Fin (m + 2) → Fin (m + 1) := Fin.cons 0 (Fin.cons 0 Fin.succ)
  let wt : Fin (m + 2) → ℝ := Fin.cons a (Fin.cons b (fun _ => 1))
  have hmap : ∀ (mu : Fin (m + 1) → ℝ) (k : Fin (m + 2)),
      mapLam mu k = wt k * mu (liftIdx k) := fun mu k => by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun t => ?_) j) k <;>
      simp [mapLam, wt, liftIdx, mul_comm]
  let rhsCoeff : (Fin (m + 1) → Fin (m + 1)) → ℝ := fun α =>
    ∑ β ∈ Finset.univ.filter (fun β : Fin (m + 1) → Fin (m + 2) => liftIdx ∘ β = α),
      multiMixedVolume (R ∘ β) * ∏ t : Fin (m + 1), wt (β t)
  have hrhs_form : ∀ mu : Fin (m + 1) → ℝ,
      multiForm (m + 1) (m + 2) (fun β => multiMixedVolume (R ∘ β)) (mapLam mu) =
        multiForm (m + 1) (m + 1) rhsCoeff mu := by
    intro mu
    unfold multiForm rhsCoeff
    simp_rw [Finset.sum_mul, hmap]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun β : Fin (m + 1) → Fin (m + 2) => liftIdx ∘ β)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β hβ => ?_
    have hcomp : liftIdx ∘ β = α := (Finset.mem_filter.mp hβ).2
    rw [Finset.prod_mul_distrib, ← hcomp]
    simp only [Function.comp_apply]
    ring
  have hrhs_symm : ∀ α (σ : Equiv.Perm (Fin (m + 1))), rhsCoeff (α ∘ σ) = rhsCoeff α := by
    intro α σ
    unfold rhsCoeff
    refine Finset.sum_bij (fun β _ => β ∘ σ.symm) ?_ ?_ ?_ ?_
    · intro β hβ
      rw [Finset.mem_filter] at hβ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      funext t
      have := congrFun hβ.2 (σ.symm t)
      simpa using this
    · intro β₁ _ β₂ _ heq
      funext t
      have := congrFun heq (σ t)
      simpa using this
    · intro β hβ
      rw [Finset.mem_filter] at hβ
      refine ⟨β ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · funext t
        have := congrFun hβ.2 (σ t)
        simpa using this
      · funext t; simp
    · intro β _
      congr 1
      · exact (multiMixedVolume_comp_equiv (R ∘ β) σ.symm).symm
      · exact (Equiv.prod_comp σ.symm (fun t => wt (β t))).symm
  have hcoeff_eq := multiForm_coeff_eq_of_eq
    (c₁ := fun α => multiMixedVolume (P ∘ α))
    (c₂ := rhsCoeff)
    (fun α σ => multiMixedVolume_comp_equiv (P ∘ α) σ)
    hrhs_symm
    (fun mu hmu => by rw [hvol_eq mu fun t => (hmu t).le, hrhs_form mu])
    id
  -- compute `rhsCoeff id`: only two functions `β` satisfy `liftIdx ∘ β = id`
  let βA : Fin (m + 1) → Fin (m + 2) := Fin.cons 0 (fun t => t.succ.succ)
  let βB : Fin (m + 1) → Fin (m + 2) := Fin.cons (Fin.succ 0) (fun t => t.succ.succ)
  have hβAB : βA ≠ βB := fun h => by
    have := congrFun h 0
    simp [βA, βB] at this
  have hfilter : Finset.univ.filter (fun β : Fin (m + 1) → Fin (m + 2) => liftIdx ∘ β = id) =
      {βA, βB} := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hβ
      have h0 : liftIdx (β 0) = 0 := congrFun hβ 0
      have htail : ∀ t : Fin m, β t.succ = t.succ.succ := fun t => by
        have ht : liftIdx (β t.succ) = t.succ := congrFun hβ t.succ
        revert ht
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun s => ?_) j) (β t.succ)
        · intro h; simp [liftIdx] at h; exact absurd h.symm (Fin.succ_ne_zero t)
        · intro h; simp [liftIdx] at h; exact absurd h.symm (Fin.succ_ne_zero t)
        · intro hs
          simp only [liftIdx, Fin.cons_succ] at hs
          exact congrArg Fin.succ (congrArg Fin.succ (Fin.succ_injective _ hs))
      have h0cases : β 0 = 0 ∨ β 0 = Fin.succ 0 := by
        revert h0
        refine Fin.cases (fun _ => Or.inl rfl) (fun j => Fin.cases (fun _ => Or.inr rfl)
          (fun s hs => by simp [liftIdx] at hs) j) (β 0)
      rcases h0cases with h0A | h0B
      · left
        funext i
        refine Fin.cases (by simpa [βA] using h0A) (fun t => by simpa [βA] using htail t) i
      · right
        funext i
        refine Fin.cases (by simpa [βB] using h0B) (fun t => by simpa [βB] using htail t) i
    · rintro (rfl | rfl)
      · funext i; refine Fin.cases ?_ (fun t => ?_) i <;> simp [βA, liftIdx]
      · funext i; refine Fin.cases ?_ (fun t => ?_) i <;> simp [βB, liftIdx]
  have hRA : R ∘ βA = Fin.cons A Q := by
    funext i; refine Fin.cases ?_ (fun t => ?_) i <;> simp [R, βA]
  have hRB : R ∘ βB = Fin.cons B Q := by
    funext i; refine Fin.cases ?_ (fun t => ?_) i <;> simp [R, βB]
  have hwtA : (∏ t : Fin (m + 1), wt (βA t)) = a := by
    rw [Fin.prod_univ_succ]
    simp [wt, βA]
  have hwtB : (∏ t : Fin (m + 1), wt (βB t)) = b := by
    rw [Fin.prod_univ_succ]
    simp [wt, βB]
  change multiMixedVolume (P ∘ id) = _
  rw [hcoeff_eq]
  unfold rhsCoeff
  rw [hfilter, Finset.sum_pair hβAB, hRA, hRB, hwtA, hwtB]
  ring

/-- Positive homogeneity in the first slot of `multiMixedVolume`. -/
theorem multiMixedVolume_cons_smul {m : ℕ} {A : Set (Fin (m + 1) → ℝ)}
    {Q : Fin m → Set (Fin (m + 1) → ℝ)} (hA : IsPolytope A) (hQ : ∀ k, IsPolytope (Q k))
    {a : ℝ} (ha : 0 ≤ a) :
    multiMixedVolume (Fin.cons (a • A) Q) = a * multiMixedVolume (Fin.cons A Q) := by
  have h := multiMixedVolume_cons_smul_add_smul hA hA hQ ha le_rfl
  rw [Set.zero_smul_set hA.isConvexBody.1] at h
  rw [add_zero, zero_mul, add_zero] at h
  exact h

/-- **Agreement with two-polytope `mixedVolume`**: when `i ≤ n` and `P` consists of `i` copies of
`L` and `n - i` copies of `K`, `multiMixedVolume P = mixedVolume K L i`. -/
theorem multiMixedVolume_eq_mixedVolume {n : ℕ} {K L : Set (Fin n → ℝ)}
    (hK : IsPolytope K) (hL : IsPolytope L) {i : ℕ} (hi : i ≤ n) :
    multiMixedVolume (fun t : Fin n => if t.1 < i then L else K) = mixedVolume K L i := by
  classical
  let P : Fin 2 → Set (Fin n → ℝ) := ![K, L]
  have hP : ∀ k : Fin 2, IsPolytope (P k) := fun k => by
    fin_cases k
    · exact hK
    · exact hL
  let V : ℕ → ℝ := fun j => multiMixedVolume (fun t : Fin n => if t.1 < j then L else K)
  have hV0 : ∀ j, 0 ≤ V j := fun j =>
    multiMixedVolume_nonneg fun t => by split_ifs <;> assumption
  have hα_val : ∀ α : Fin n → Fin 2,
      multiMixedVolume (P ∘ α) = V (Finset.univ.filter (fun t : Fin n => α t = 1)).card := by
    intro α
    set S : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => α t = 1) with hS
    set k := S.card with hk
    set T : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => t.1 < k) with hT
    have hTcard : T.card = k := by
      have hklen : k ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hbij : T = (Finset.range k).attach.image
          (fun x => (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hklen⟩ : Fin n)) := by
        ext t
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists]
        constructor
        · intro ht
          exact ⟨t.1, Finset.mem_range.mpr ht, rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact Finset.mem_range.mp hm
      rw [hbij, Finset.card_image_of_injective _ (fun x y hxy => by
        exact Subtype.ext (congrArg Fin.val hxy)), Finset.card_attach, Finset.card_range]
    have hcard_compl : (Sᶜ : Finset (Fin n)).card = (Tᶜ : Finset (Fin n)).card := by
      rw [Finset.card_compl, Finset.card_compl, hTcard]
    let e₁ : {t : Fin n // t ∈ T} ≃ {t : Fin n // t ∈ S} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_coe, hTcard, hk])
    let e₂ : {t : Fin n // t ∈ Tᶜ} ≃ {t : Fin n // t ∈ Sᶜ} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_coe, hTcard, hk])
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun t => if ht : t ∈ T then (e₁ ⟨t, ht⟩).1 else (e₂ ⟨t, Finset.mem_compl.mpr ht⟩).1
        invFun := fun s => if hs : s ∈ S then (e₁.symm ⟨s, hs⟩).1 else (e₂.symm ⟨s, Finset.mem_compl.mpr hs⟩).1
        left_inv := fun t => by
          by_cases ht : t ∈ T
          · simp [ht, (e₁ ⟨t, ht⟩).2]
          · have h2 : (e₂ ⟨t, Finset.mem_compl.mpr ht⟩).1 ∉ S :=
              Finset.mem_compl.mp (e₂ ⟨t, Finset.mem_compl.mpr ht⟩).2
            simp [ht, h2]
        right_inv := fun s => by
          by_cases hs : s ∈ S
          · simp [hs, (e₁.symm ⟨s, hs⟩).2]
          · have h2 : (e₂.symm ⟨s, Finset.mem_compl.mpr hs⟩).1 ∉ T :=
              Finset.mem_compl.mp (e₂.symm ⟨s, Finset.mem_compl.mpr hs⟩).2
            simp [hs, h2] }
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    have hcomp : (P ∘ α) ∘ σ = fun t : Fin n => if t.1 < k then L else K := by
      funext t
      change P (α (σ t)) = _
      by_cases ht : t.1 < k
      · have htT : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
        have hσS : σ t ∈ S := by
          have : σ t = (e₁ ⟨t, htT⟩).1 := by simp [σ, htT]
          rw [this]; exact (e₁ ⟨t, htT⟩).2
        have hα1 : α (σ t) = 1 := (Finset.mem_filter.mp hσS).2
        simp only [ht, ite_true, hα1]
        rfl
      · have htT : t ∉ T := fun h => ht (Finset.mem_filter.mp h).2
        have hσS : σ t ∉ S := by
          have : σ t = (e₂ ⟨t, Finset.mem_compl.mpr htT⟩).1 := by simp [σ, htT]
          rw [this]; exact Finset.mem_compl.mp (e₂ ⟨t, Finset.mem_compl.mpr htT⟩).2
        have hα0 : α (σ t) = 0 := by
          have hne : α (σ t) ≠ 1 := fun h => hσS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact (hfin2 (α (σ t))).resolve_right hne
        simp only [ht, ite_false, hα0]
        rfl
    rw [← multiMixedVolume_comp_equiv (P ∘ α) σ, hcomp]
  refine mixedVolume_unique hK hL V hV0 (fun a b ha hb => ?_) i hi
  have hvol := volume_finsetSum_smul_eq_multiMixedVolume hP (lam := ![a, b])
    (fun k => by fin_cases k <;> simp [ha.le, hb.le])
  have hsum : (∑ k : Fin 2, (![a, b] k) • P k) = a • K + b • L := by
    simp [Fin.sum_univ_two, P]
  rw [hsum] at hvol
  rw [hvol]
  congr 1
  unfold multiForm
  -- group `α : Fin n → Fin 2` by `j = |{t | α t = 1}|`
  have hfib : (∑ α : Fin n → Fin 2, multiMixedVolume (P ∘ α) * ∏ t : Fin n, ![a, b] (α t)) =
      ∑ j ∈ Finset.range (n + 1),
        ∑ α ∈ Finset.univ.filter (fun α : Fin n → Fin 2 =>
          (Finset.univ.filter (fun t : Fin n => α t = 1)).card = j),
          multiMixedVolume (P ∘ α) * ∏ t : Fin n, ![a, b] (α t) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun α : Fin n → Fin 2 => (Finset.univ.filter (fun t : Fin n => α t = 1)).card)
      (t := Finset.range (n + 1))]
    intro α _
    rw [Finset.mem_range]
    have hle : (Finset.univ.filter (fun t : Fin n => α t = 1)).card ≤ n := by
      have := Finset.card_le_univ (Finset.univ.filter (fun t : Fin n => α t = 1))
      rwa [Fintype.card_fin] at this
    omega
  rw [hfib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hprod : ∀ α ∈ Finset.univ.filter (fun α : Fin n → Fin 2 =>
      (Finset.univ.filter (fun t : Fin n => α t = 1)).card = j),
      multiMixedVolume (P ∘ α) * ∏ t : Fin n, ![a, b] (α t) = a ^ (n - j) * b ^ j * V j := by
    intro α hα
    have hcard : (Finset.univ.filter (fun t : Fin n => α t = 1)).card = j :=
      (Finset.mem_filter.mp hα).2
    rw [hα_val α, hcard]
    set S1 := Finset.univ.filter (fun t : Fin n => α t = 1) with hS1
    set S0 := Finset.univ.filter (fun t : Fin n => α t ≠ 1) with hS0
    have hS0card : S0.card = n - j := by
      have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun t : Fin n => α t = 1)
      rw [Finset.card_univ, Fintype.card_fin] at hadd
      change S1.card + S0.card = n at hadd
      omega
    have hpart : (∏ t : Fin n, ![a, b] (α t)) =
        (∏ t ∈ S1, ![a, b] (α t)) * (∏ t ∈ S0, ![a, b] (α t)) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin n => α t = 1) _).symm
    have hp1 : (∏ t ∈ S1, ![a, b] (α t)) = b ^ j := by
      have : ∀ t ∈ S1, ![a, b] (α t) = b := fun t ht => by
        rw [(Finset.mem_filter.mp ht).2]; rfl
      rw [Finset.prod_congr rfl this, Finset.prod_const, hcard]
    have hp0 : (∏ t ∈ S0, ![a, b] (α t)) = a ^ (n - j) := by
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
      have : ∀ t ∈ S0, ![a, b] (α t) = a := fun t ht => by
        have hne : α t ≠ 1 := (Finset.mem_filter.mp ht).2
        rw [(hfin2 (α t)).resolve_right hne]
        rfl
      rw [Finset.prod_congr rfl this, Finset.prod_const, hS0card]
    rw [hpart, hp1, hp0]
    ring
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul]
  -- count `α : Fin n → Fin 2` with `j` ones = `n.choose j`
  have hcount : (Finset.univ.filter (fun α : Fin n → Fin 2 =>
      (Finset.univ.filter (fun t : Fin n => α t = 1)).card = j)).card = n.choose j := by
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    have hbij : (Finset.univ.filter (fun α : Fin n → Fin 2 =>
        (Finset.univ.filter (fun t : Fin n => α t = 1)).card = j)).card =
        (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_bij (fun α _ => Finset.univ.filter (fun t : Fin n => α t = 1))
        ?_ ?_ ?_
      · intro α hα
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hα).2⟩
      · intro α₁ _ α₂ _ heq
        funext t
        have hiff : α₁ t = 1 ↔ α₂ t = 1 := by
          have := Finset.ext_iff.mp heq t
          simpa using this
        rcases hfin2 (α₁ t) with h1 | h1 <;> rcases hfin2 (α₂ t) with h2 | h2
        · rw [h1, h2]
        · exfalso; have := hiff.mpr h2; rw [h1] at this; exact zero_ne_one this
        · exfalso; have := hiff.mp h1; rw [h2] at this; exact zero_ne_one this
        · rw [h1, h2]
      · intro S hS
        refine ⟨fun t => if t ∈ S then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hset : Finset.univ.filter (fun t : Fin n => (if t ∈ S then (1 : Fin 2) else 0) = 1) = S := by
            ext t; simp
          rw [hset]
          exact (Finset.mem_powersetCard.mp hS).2
        · ext t; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcount]
  ring

end MultiMixedVolume

end PosetSharedMiddle
