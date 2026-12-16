import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volumes of chains of coordinates

For a finite type `ι`, an injective `p : ι → ℕ` and a measurable `S ⊆ ℝ`, the points of `S^ι`
that are strictly increasing along `p` form `chainSet p S`, of volume
`vol(S)^|ι| / |ι|!` (`volume_chainSet`). The proof is the symmetry argument: the `|ι|!` orders of
the coordinates give disjoint sets of equal volume (`volume_chainSet_equiv_eq`), which cover
`S^ι` up to the null set where two coordinates agree (`volume_not_injective`).

Also here, for the volumes of the slices of an order polytope (`SliceVolume.lean`):

* `lowerCount f i`, the number of `j` with `f j < f i`, and for injective `f` the bijection
  `lowerCountEquiv` onto `Fin |ι|`. A bijection `σ` onto `Fin |ι|` along which `f` strictly
  increases is `lowerCount f` (`val_eq_lowerCount`).
* `volume_eq_add_eq_zero`: `{v | v i = v j + c}` is null for `i ≠ j`.
* `measurePreserving_shear`: `s ↦ s - D(s i₀)` preserves volume when `D(c) i₀ = 0`.
* `volume_subtype_prod`: the volume of a set given by conditions on two complementary blocks
  of coordinates is the product of the volumes.
-/

namespace PosetSharedMiddle

open MeasureTheory Set

variable {ι : Type*} [Fintype ι]

/-! ### Ranks -/

section LowerCount

variable {β : Type*} [LinearOrder β]

/-- The number of `j` with `f j < f i`. -/
def lowerCount (f : ι → β) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => f j < f i).card

theorem lowerCount_lt_lowerCount {f : ι → β} {i j : ι} (h : f i < f j) :
    lowerCount f i < lowerCount f j := by
  unfold lowerCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [h], by simp⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans h

theorem lowerCount_lt_card (f : ι → β) (i : ι) : lowerCount f i < Fintype.card ι := by
  unfold lowerCount
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
  exact ⟨i, Finset.mem_univ _, by simp⟩

theorem lowerCount_lt_lowerCount_iff {f : ι → β} (hf : Function.Injective f) {i j : ι} :
    lowerCount f i < lowerCount f j ↔ f i < f j := by
  refine ⟨fun h => ?_, lowerCount_lt_lowerCount⟩
  rcases lt_trichotomy (f i) (f j) with hlt | heq | hgt
  · exact hlt
  · rw [hf heq] at h
    exact absurd h (lt_irrefl _)
  · exact absurd (lowerCount_lt_lowerCount hgt) (not_lt.mpr h.le)

/-- For injective `f`, `lowerCount f` is a bijection onto `Fin |ι|`. -/
noncomputable def lowerCountEquiv {f : ι → β} (hf : Function.Injective f) :
    ι ≃ Fin (Fintype.card ι) :=
  Equiv.ofBijective (fun i => ⟨lowerCount f i, lowerCount_lt_card f i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => by
        by_contra hne
        have h' : lowerCount f i = lowerCount f j := Fin.mk.inj_iff.mp h
        rcases lt_or_gt_of_ne (hf.ne hne) with hlt | hgt
        · exact (lowerCount_lt_lowerCount hlt).ne h'
        · exact (lowerCount_lt_lowerCount hgt).ne' h',
       by simp⟩)

theorem lowerCountEquiv_lt_iff {f : ι → β} (hf : Function.Injective f) {i j : ι} :
    lowerCountEquiv hf i < lowerCountEquiv hf j ↔ f i < f j :=
  lowerCount_lt_lowerCount_iff hf

/-- If `f` strictly increases along a bijection `σ` onto `Fin |ι|`, then `σ` is
`lowerCount f`. -/
theorem val_eq_lowerCount {f : ι → β} (σ : ι ≃ Fin (Fintype.card ι))
    (h : ∀ i j, σ i < σ j → f i < f j) (i : ι) : (σ i : ℕ) = lowerCount f i := by
  have hiff : ∀ j, σ j < σ i ↔ f j < f i := by
    intro j
    refine ⟨h j i, fun hf => ?_⟩
    rcases lt_trichotomy (σ j) (σ i) with hlt | heq | hgt
    · exact hlt
    · rw [σ.injective heq] at hf
      exact absurd hf (lt_irrefl _)
    · exact absurd (h i j hgt) (not_lt.mpr hf.le)
  unfold lowerCount
  rw [← Fin.card_Iio (σ i)]
  refine (Finset.card_equiv σ fun j => ?_).symm
  simp [hiff j]

end LowerCount

/-! ### Null sets -/

/-- `{v | v i = v j + c}` is a hyperplane, hence null, for `i ≠ j`. -/
theorem volume_eq_add_eq_zero [DecidableEq ι] {i j : ι} (hij : i ≠ j) (c : ℝ) :
    volume {v : ι → ℝ | v i = v j + c} = 0 := by
  let f : (ι → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j
  let A : AffineSubspace ℝ (ι → ℝ) := AffineSubspace.mk' (Pi.single i c) (LinearMap.ker f)
  have hmem : ∀ v : ι → ℝ, v ∈ A ↔ v i - c - v j = 0 := by
    intro v
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
    simp [f, hij.symm]
  have hsub : {v : ι → ℝ | v i = v j + c} ⊆ A := by
    intro v hv
    rw [Set.mem_ofPred_eq] at hv
    show v ∈ A
    rw [hmem]
    linarith
  have hA : A ≠ ⊤ := by
    intro htop
    have h1 : (Pi.single i (c + 1) : ι → ℝ) ∈ A := htop ▸ AffineSubspace.mem_top ℝ (ι → ℝ) _
    rw [hmem] at h1
    simp [hij.symm] at h1
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume A hA)

/-- Points with two equal coordinates form a null set. -/
theorem volume_not_injective : volume {v : ι → ℝ | ¬ Function.Injective v} = 0 := by
  classical
  have hsub : {v : ι → ℝ | ¬ Function.Injective v} ⊆
      ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {v : ι → ℝ | v i = v j + 0} := by
    intro v hv
    rw [Set.mem_ofPred_eq] at hv
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, v i = v j ∧ i ≠ j := by
      simpa [Function.Injective] using hv
    simp only [Set.mem_iUnion]
    exact ⟨i, j, hne, by simp [hij]⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => volume_eq_add_eq_zero hij 0)

/-! ### Chains -/

/-- The points of `S^ι` that are strictly increasing along `p`. -/
def chainSet (p : ι → ℕ) (S : Set ℝ) : Set (ι → ℝ) :=
  {v | (∀ i j, p i < p j → v i < v j) ∧ ∀ i, v i ∈ S}

theorem measurableSet_chainSet (p : ι → ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (chainSet p S) := by
  have h1 : MeasurableSet {v : ι → ℝ | ∀ i j, p i < p j → v i < v j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have h2 : MeasurableSet {v : ι → ℝ | ∀ i, v i ∈ S} := by
    have := MeasurableSet.univ_pi (fun _ : ι => hS)
    simpa [Set.pi] using this
  exact h1.inter h2

omit [Fintype ι] in
theorem chainSet_subset_pi (p : ι → ℕ) (S : Set ℝ) :
    chainSet p S ⊆ Set.pi Set.univ fun _ => S :=
  fun _ hv i _ => hv.2 i

omit [Fintype ι] in
theorem piCongrLeft_apply_eq (π : ι ≃ ι) (v : ι → ℝ) (i : ι) :
    MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) π v i = v (π.symm i) := by
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- All orders of the coordinates give chains of the same volume. -/
theorem volume_chainSet_equiv_eq (ρ ρ' : ι ≃ Fin (Fintype.card ι)) (S : Set ℝ) :
    volume (chainSet (fun i => (ρ i : ℕ)) S) = volume (chainSet (fun i => (ρ' i : ℕ)) S) := by
  let π : ι ≃ ι := ρ'.trans ρ.symm
  have hπ : ∀ i, ρ (π i) = ρ' i := fun i => by simp [π]
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) π
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) π
  have hpre : e ⁻¹' chainSet (fun i => (ρ i : ℕ)) S = chainSet (fun i => (ρ' i : ℕ)) S := by
    ext v
    simp only [Set.mem_preimage, chainSet, Set.mem_ofPred_eq, e, piCongrLeft_apply_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun a b hab => ?_, fun a => ?_⟩
      · have := h1 (π a) (π b) (by rw [hπ, hπ]; exact hab)
        simpa using this
      · simpa using h2 (π a)
    · rintro ⟨h1, h2⟩
      refine ⟨fun a b hab => h1 _ _ ?_, fun a => h2 _⟩
      rw [← hπ (π.symm a), ← hπ (π.symm b)]
      simpa using hab
  rw [← hpre, he.measure_preimage_equiv]

/-- The chains of the `|ι|!` orders of the coordinates tile `S^ι` up to a null set. -/
theorem sum_volume_chainSet [DecidableEq ι] {S : Set ℝ} (hS : MeasurableSet S) :
    ∑ ρ : ι ≃ Fin (Fintype.card ι), volume (chainSet (fun i => (ρ i : ℕ)) S) =
      volume S ^ Fintype.card ι := by
  have hdisj : Pairwise (Function.onFun Disjoint
      fun ρ : ι ≃ Fin (Fintype.card ι) => chainSet (fun i => (ρ i : ℕ)) S) := by
    intro ρ ρ' hne
    rw [Function.onFun, Set.disjoint_left]
    intro v hv hv'
    apply hne
    ext i
    rw [val_eq_lowerCount ρ (fun a b h => hv.1 a b h) i,
      val_eq_lowerCount ρ' (fun a b h => hv'.1 a b h) i]
  have hcover : (Set.pi Set.univ fun _ => S) ⊆
      (⋃ ρ : ι ≃ Fin (Fintype.card ι), chainSet (fun i => (ρ i : ℕ)) S) ∪
        {v : ι → ℝ | ¬ Function.Injective v} := by
    intro v hv
    by_cases hinj : Function.Injective v
    · left
      rw [Set.mem_iUnion]
      exact ⟨lowerCountEquiv hinj, fun a b h => (lowerCountEquiv_lt_iff hinj).mp h,
        fun a => hv a (Set.mem_univ a)⟩
    · exact Or.inr hinj
  have hunion : volume (⋃ ρ : ι ≃ Fin (Fintype.card ι), chainSet (fun i => (ρ i : ℕ)) S) =
      volume (Set.pi Set.univ fun _ : ι => S) := by
    apply le_antisymm
    · exact measure_mono (Set.iUnion_subset fun ρ => chainSet_subset_pi _ S)
    · calc volume (Set.pi Set.univ fun _ : ι => S)
          ≤ volume ((⋃ ρ : ι ≃ Fin (Fintype.card ι), chainSet (fun i => (ρ i : ℕ)) S) ∪
              {v : ι → ℝ | ¬ Function.Injective v}) := measure_mono hcover
        _ ≤ volume (⋃ ρ : ι ≃ Fin (Fintype.card ι), chainSet (fun i => (ρ i : ℕ)) S) +
              volume {v : ι → ℝ | ¬ Function.Injective v} := measure_union_le _ _
        _ = volume (⋃ ρ : ι ≃ Fin (Fintype.card ι), chainSet (fun i => (ρ i : ℕ)) S) := by
            rw [volume_not_injective, add_zero]
  have hU := measure_iUnion (μ := volume) hdisj (fun ρ => measurableSet_chainSet _ hS)
  rw [tsum_fintype] at hU
  rw [← hU, hunion, volume_pi_pi]
  simp [Finset.prod_const, Finset.card_univ]

/-- **Volume of a chain**: `vol {v ∈ S^ι : v strictly increasing along p} = vol(S)^|ι| / |ι|!`
for injective `p`. -/
theorem volume_chainSet {p : ι → ℕ} (hp : Function.Injective p) {S : Set ℝ}
    (hS : MeasurableSet S) :
    volume (chainSet p S) = volume S ^ Fintype.card ι / (Fintype.card ι).factorial := by
  classical
  let ρ₀ := lowerCountEquiv hp
  have hp' : chainSet p S = chainSet (fun i => (ρ₀ i : ℕ)) S := by
    ext v
    simp only [chainSet, Set.mem_ofPred_eq]
    have key : ∀ i j, p i < p j ↔ (ρ₀ i : ℕ) < ρ₀ j := fun i j =>
      (lowerCountEquiv_lt_iff hp).symm
    simp only [key]
  have hsum := sum_volume_chainSet (ι := ι) hS
  rw [Finset.sum_congr rfl (fun ρ _ => volume_chainSet_equiv_eq ρ ρ₀ S), Finset.sum_const,
    Finset.card_univ, Fintype.card_equiv (Fintype.equivFin ι), nsmul_eq_mul] at hsum
  rw [hp', ← hsum, mul_comm, ENNReal.mul_div_cancel_right]
  · exact_mod_cast (Nat.factorial_pos _).ne'
  · exact ENNReal.natCast_ne_top _

/-! ### Changes of variables -/

/-- **Shear**: for `D : ℝ → ι → ℝ` continuous with `D c i₀ = 0`, the map `s ↦ s - D(s i₀)`
preserves volume (it fixes `s i₀` and translates the other coordinates). -/
theorem measurePreserving_shear [DecidableEq ι] (i₀ : ι) {D : ℝ → ι → ℝ} (hD : Continuous D)
    (h0 : ∀ c, D c i₀ = 0) :
    MeasurePreserving (fun s : ι → ℝ => s - D (s i₀)) volume volume := by
  let _ : Fintype {i // i = i₀} := Subtype.fintype _
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· = i₀)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) (· = i₀)
  let g : ({i // i = i₀} → ℝ) → ({i // ¬ i = i₀} → ℝ) → ({i // ¬ i = i₀} → ℝ) :=
    fun a b => b - fun k : {i // ¬ i = i₀} => D (a ⟨i₀, rfl⟩) k
  have hgc : Continuous (Function.uncurry g) := by
    refine continuous_snd.sub (continuous_pi fun k => ?_)
    exact (continuous_apply (k : ι)).comp (hD.comp ((continuous_apply _).comp continuous_fst))
  have hg : MeasurePreserving
      (fun q : ({i // i = i₀} → ℝ) × ({i // ¬ i = i₀} → ℝ) => (id q.1, g q.1 q.2))
      (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (MeasurePreserving.id volume) hgc.measurable
      (Filter.Eventually.of_forall fun a => map_sub_right_eq_self volume _)
  have hcomp := he.symm.comp (hg.comp he)
  convert hcomp using 1
  funext s i
  simp only [Function.comp_apply, e, g, MeasurableEquiv.piEquivPiSubtypeProd_apply,
    MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, id, Pi.sub_apply]
  by_cases hi : i = i₀
  · subst hi
    simp [h0]
  · simp [hi]

/-- The volume of a set given by one condition on each of two complementary blocks of
coordinates is the product of the volumes. -/
theorem volume_subtype_prod (q : ι → Prop) [DecidablePred q] (A : Set ({i // q i} → ℝ))
    (B : Set ({i // ¬ q i} → ℝ)) :
    volume {v : ι → ℝ | (fun i : {i // q i} => v i) ∈ A ∧ (fun i : {i // ¬ q i} => v i) ∈ B} =
      volume A * volume B := by
  have he := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) q
  have hset : {v : ι → ℝ | (fun i : {i // q i} => v i) ∈ A ∧
      (fun i : {i // ¬ q i} => v i) ∈ B} =
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) q ⁻¹' (A ×ˢ B) := by
    ext v
    simp [MeasurableEquiv.piEquivPiSubtypeProd_apply]
  rw [hset, he.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]

end PosetSharedMiddle
