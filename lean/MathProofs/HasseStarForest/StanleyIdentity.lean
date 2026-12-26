import MathProofs.HasseStarForest.OracleResidue

/-! # Stanley's identity for a finite poset

The number of linear extensions of a finite poset is `n!` times the volume of its order polytope
[Stanley, Two poset polytopes, Corollary 4.2].  The proof reads the order polytope as the union
of the chambers of its linear extensions.  The chamber of a labelling `f : X ≃ Fin (card X)` is
the set of valuations of the labels whose coordinates do not decrease along `f`; it is the
pullback of the ordered simplex under a change of coordinates that preserves Lebesgue measure,
so it has volume `1 / n!`.  The chamber of a linear extension lies in the order polytope, and
every point of the order polytope lies in the chamber of a linear extension: order the labels
by the value of the point, breaking ties by a linear order that extends the poset.  The chambers
of two distinct labellings meet only where two coordinates coincide, a hyperplane, and a
hyperplane has volume zero; so the volumes of the chambers add up to the number of linear
extensions over `n!`.

For the oracle poset this is `OracleResidue.StanleyIdentity`, and Theorem E of the paper,
`OracleResidue.extensionCount_residue_of_stanley`, becomes `oracleResidue` below. -/

namespace HasseStarForest.StanleyIdentity

open scoped BigOperators ENNReal

open MeasureTheory Set

open IntervalStarHasse Cut IntervalStarOracleSize OracleResidue OrderPolytope FiberedIntegral
  SignedFilter IntervalPrimeFilter

section Hyperplane

variable {X : Type*} [Fintype X]

/-- A hyperplane of valuations in which two labels coincide has volume zero: it is a proper
vector subspace of the finite-dimensional space of valuations. -/
theorem volume_hyperplane (a b : X) (hab : a ≠ b) : volume {x : X → ℝ | x a = x b} = 0 := by
  classical
  have hH := isAddHaarMeasure_volume_pi X
  set L : (X → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) a -
    LinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) b with hL
  have hL0 : L ≠ 0 := by
    intro h
    have h0 : L (Pi.single a 1) = 0 := by rw [h]; simp
    simp only [hL, LinearMap.sub_apply, LinearMap.proj_apply, Pi.single_apply, hab.symm, ite_false]
      at h0
    norm_num at h0
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro h
    exact hL0 (LinearMap.ker_eq_top.1 h)
  have h := @MeasureTheory.Measure.addHaar_submodule (X → ℝ) _ _ _ _ _ volume hH (LinearMap.ker L)
    hker
  have hset : {x : X → ℝ | x a = x b} = ↑(LinearMap.ker L) := by
    ext x
    simp [hL, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply, sub_eq_zero]
  rw [hset]
  exact h

/-- A monotone bijection of `Fin n` onto itself is the identity. -/
theorem eq_id_of_monotone {n : ℕ} (h : Fin n ≃ Fin n) (hm : Monotone h) (i : Fin n) : h i = i := by
  have hstrict : StrictMono h := fun a b hab =>
    lt_of_le_of_ne (hm hab.le) (fun he => hab.ne (h.injective he))
  have hinv : StrictMono h.symm := by
    intro a b hab
    by_contra hcon
    have hle : h.symm b ≤ h.symm a := le_of_not_gt hcon
    have h' := hm hle
    rw [h.apply_symm_apply, h.apply_symm_apply] at h'
    exact (lt_iff_le_not_ge.mp hab).2 h'
  have hle : ∀ g : Fin n ≃ Fin n, StrictMono g → ∀ i : Fin n, (i : ℕ) ≤ (g i : ℕ) :=
    fun g hg i => StrictMono.id_le hg i
  have h1 : (i : ℕ) ≤ (h i : ℕ) := hle h hstrict i
  have h2 : ((h i : Fin n) : ℕ) ≤ (h.symm (h i : Fin n) : ℕ) := hle h.symm hinv (h i)
  simp only [Equiv.symm_apply_apply] at h2
  exact Fin.ext (le_antisymm h2 h1)

end Hyperplane

section Chambers

variable {X : Type*} [Fintype X]

/-- Reading a valuation along a labelling of the labels: a change of coordinates. -/
def along (f : X ≃ Fin (Fintype.card X)) : (X → ℝ) ≃ᵐ (Fin (Fintype.card X) → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : X => ℝ) f.symm).symm

theorem along_apply (f : X ≃ Fin (Fintype.card X)) (x : X → ℝ) (i : Fin (Fintype.card X)) :
    along f x i = x (f.symm i) := rfl

theorem continuous_along (f : X ≃ Fin (Fintype.card X)) : Continuous (along f) :=
  continuous_pi fun _ => continuous_apply _

theorem measurePreserving_along (f : X ≃ Fin (Fintype.card X)) :
    MeasurePreserving (along f) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : X => ℝ) f.symm).symm

/-- The chamber of a labelling: the valuations whose coordinates do not decrease along it. -/
def chamber (f : X ≃ Fin (Fintype.card X)) : Set (X → ℝ) :=
  along f ⁻¹' orderedSimplex (Fintype.card X) 1

theorem mem_chamber {f : X ≃ Fin (Fintype.card X)} {x : X → ℝ} :
    x ∈ chamber f ↔ Monotone (fun i => x (f.symm i)) ∧
      ∀ i, x (f.symm i) ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [chamber, Set.mem_preimage, mem_orderedSimplex]
  have h : (along f) x = fun i => x (f.symm i) := funext (along_apply f x)
  rw [h]

theorem isClosed_chamber (f : X ≃ Fin (Fintype.card X)) : IsClosed (chamber f) :=
  (isClosed_orderedSimplex _ _).preimage (continuous_along f)

theorem measurableSet_chamber (f : X ≃ Fin (Fintype.card X)) : MeasurableSet (chamber f) :=
  (isClosed_chamber f).measurableSet

/-- Every chamber is the ordered simplex in other coordinates and has volume `1 / n!`. -/
theorem volume_chamber (f : X ≃ Fin (Fintype.card X)) :
    volume (chamber f) = ENNReal.ofReal (((Fintype.card X).factorial : ℕ) : ℝ)⁻¹ := by
  rw [chamber, show volume (along f ⁻¹' orderedSimplex (Fintype.card X) 1)
      = volume (orderedSimplex (Fintype.card X) 1) from by
    rw [← (measurePreserving_along f).map_eq]
    exact (Measure.map_apply (along f).measurable (measurableSet_orderedSimplex _ _)).symm,
      volume_orderedSimplex]

/-- The chamber of a labelling that respects the relation lies in the order polytope. -/
theorem chamber_subset_orderPolytope {r : X → X → Prop} {f : X ≃ Fin (Fintype.card X)}
    (hf : ∀ a b, r a b → f a ≤ f b) : chamber f ⊆ orderPolytope r := by
  intro x hx
  obtain ⟨hmono, hrange⟩ := mem_chamber.1 hx
  refine ⟨fun v => ?_, fun a b hab => ?_⟩
  · rw [← f.symm_apply_apply v]
    exact hrange (f v)
  · have h := hmono (hf a b hab)
    dsimp only at h
    rw [f.symm_apply_apply, f.symm_apply_apply] at h
    exact h

/-- Every point of the order polytope of a finite poset lies in the chamber of a labelling
that respects the order: rank the labels by the value of the point, breaking ties by a labelling
that respects the order. -/
theorem exists_chamber_mem [PartialOrder X] {x : X → ℝ}
    (hx : x ∈ orderPolytope (X := X) (fun a b : X => a ≤ b)) :
    ∃ f : X ≃ Fin (Fintype.card X), (∀ a b : X, a ≤ b → f a ≤ f b) ∧ x ∈ chamber f := by
  classical
  -- a labelling that respects the order, from a linear order extending it
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card X) ≃o LinearExtension X) :=
    ⟨@Fintype.orderIsoFinOfCardEq (LinearExtension X) _ (inferInstanceAs (Fintype X)) _ rfl⟩
  let g : X ≃ Fin (Fintype.card X) := (Equiv.refl X : X ≃ LinearExtension X).trans e.symm.toEquiv
  have hg : ∀ a b : X, a ≤ b → g a ≤ g b := fun a b h =>
    (e.symm.le_iff_le).mpr (toLinearExtension.monotone' h)
  -- the key: the value of the point, then the labelling
  let key : X → X → Prop := fun a b => x a < x b ∨ (x a = x b ∧ g a < g b)
  have hirr : ∀ a, ¬ key a a := by intro a; simp [key]
  have htrans : ∀ a b c, key a b → key b c → key a c := by
    intro a b c hab hbc
    rcases hab with h | ⟨h, hgab⟩ <;> rcases hbc with h' | ⟨h', hgbc⟩
    · exact Or.inl (h.trans h')
    · exact Or.inl (h.trans_eq h')
    · exact Or.inl (h.trans_lt h')
    · exact Or.inr ⟨h.trans h', hgab.trans hgbc⟩
  -- the rank of a label: the number of labels below it in the key order
  let S : X → Finset X := fun a => Finset.univ.filter fun b => key b a
  have hcard : ∀ a b, key a b → (S a).card < (S b).card := by
    intro a b hab
    refine Finset.card_lt_card ⟨?_, fun he => ?_⟩
    · intro c hc
      simp only [S, Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, htrans c a b hc.2 hab⟩
    · have ha : a ∈ S b := by simp [S, hab]
      have ha' : a ∈ S a := he ha
      exact hirr a (by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using ha')
  have hcard_lt : ∀ a : X, (S a).card < Fintype.card X := by
    intro a
    have hna : a ∉ S a := fun h => hirr a (Finset.mem_filter.1 h).2
    have hlt : (S a).card < Finset.univ.card :=
      Finset.card_lt_card ⟨Finset.subset_univ _, fun he => hna (he (Finset.mem_univ a))⟩
    rw [Finset.card_univ] at hlt
    exact hlt
  let F : X → Fin (Fintype.card X) := fun a => ⟨(S a).card, hcard_lt a⟩
  have hkey : ∀ a b, key a b → F a < F b := fun a b hab => by
    have := hcard a b hab
    exact Fin.mk_lt_mk.2 this
  have hFmono : ∀ a b : X, a ≤ b → F a ≤ F b := by
    intro a b hab
    have hxb : x a ≤ x b := hx.2 a b hab
    have hkeyconv : ¬ key b a := by
      rintro (h | ⟨h, hgt⟩)
      · exact (lt_iff_le_not_ge.mp h).2 hxb
      · exact (lt_iff_le_not_ge.mp hgt).2 (hg a b hab)
    by_cases hc : x a = x b
    · by_cases hgc : g a = g b
      · have : a = b := by
          have : g a = g b := by rw [hgc]
          exact g.injective this
        rw [this]
      · have : key a b := Or.inr ⟨hc, lt_of_le_of_ne (hg a b hab) (fun he => hgc he)⟩
        exact (hkey a b this).le
    · have : key a b := Or.inl (lt_of_le_of_ne hxb (fun he => hc he))
      exact (hkey a b this).le
  have hFinj : Function.Injective F := by
    intro a b he
    by_contra hne
    have hxa : x a = x b := by
      by_contra h
      rcases lt_or_gt_of_ne h with h1 | h1
      · have : key a b := Or.inl h1
        exact (hkey a b this).ne he
      · have : key b a := Or.inl h1
        exact (hkey b a this).ne' he
    have hga : g a = g b := by
      by_contra h
      rcases lt_or_gt_of_ne h with h1 | h1
      · have : key a b := Or.inr ⟨hxa, h1⟩
        exact (hkey a b this).ne he
      · have : key b a := Or.inr ⟨hxa.symm, h1⟩
        exact (hkey b a this).ne' he
    exact hne (g.injective hga)
  obtain ⟨f, hf⟩ : ∃ f : X ≃ Fin (Fintype.card X), ∀ a, f a = F a :=
    ⟨Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).2 ⟨hFinj, by simp⟩),
      fun a => rfl⟩
  refine ⟨f, fun a b hab => by rw [hf, hf]; exact hFmono a b hab,
    mem_chamber.2 ⟨fun i j hij => ?_, fun i => hx.1 (f.symm i)⟩⟩
  by_contra hcon
  have hlt : x (f.symm j) < x (f.symm i) := not_le.1 hcon
  have hk : key (f.symm j) (f.symm i) := Or.inl hlt
  have := hkey _ _ hk
  rw [← hf, ← hf, f.apply_symm_apply, f.apply_symm_apply] at this
  exact (lt_iff_le_not_ge.mp this).2 hij

/-- The labellings of the labels that respect the relation form a finite type. -/
noncomputable instance [DecidableEq X] {r : X → X → Prop} : Fintype (LinearExtensions X r) := by
  classical
  exact Subtype.fintype (fun f : X ≃ Fin (Fintype.card X) => ∀ a b, r a b → f a ≤ f b)

/-- The order polytope is the union of the chambers of the labellings that respect the
order. -/
theorem orderPolytope_eq_iUnion_biUnion [DecidableEq X] [PartialOrder X] :
    orderPolytope (X := X) (fun a b : X => a ≤ b) = ⋃ f ∈ (Finset.univ : Finset (LinearExtensions X (fun a b : X => a ≤ b))), chamber f.1 := by
  classical
  ext x
  simp only [Set.mem_iUnion₂, Finset.mem_univ, exists_true_left]
  constructor
  · intro hx
    obtain ⟨f, hf, hxc⟩ := exists_chamber_mem hx
    exact ⟨⟨f, hf⟩, hxc⟩
  · rintro ⟨f, hxc⟩
    exact chamber_subset_orderPolytope f.2 hxc

/-- Two distinct labellings have chambers that meet only where two labels coincide. -/
theorem chamber_inter_subset {f g : X ≃ Fin (Fintype.card X)} (hfg : f ≠ g) :
    ∃ a b : X, a ≠ b ∧ chamber f ∩ chamber g ⊆ {x : X → ℝ | x a = x b} := by
  by_cases hmono : Monotone (f.symm.trans g)
  · -- a labelling that follows the other on every pair of labels is the same labelling
    have : f = g := by
      apply Equiv.ext
      intro a
      have h := eq_id_of_monotone _ hmono (f a)
      have h' : g a = f a := by simpa using h
      exact h'.symm
    exact absurd this hfg
  · -- otherwise some pair of labels is ordered differently by the two labellings
    have hnot : ∃ i j : Fin (Fintype.card X), i ≤ j ∧
        ¬ (f.symm.trans g) i ≤ (f.symm.trans g) j := by
      by_contra hcon
      push Not at hcon
      exact hmono fun i j hij => hcon i j hij
    obtain ⟨i, j, hij, hlt⟩ := hnot
    have hji : (f.symm.trans g) j < (f.symm.trans g) i := lt_of_not_ge hlt
    have hne : f.symm i ≠ f.symm j := by
      intro he
      have hij' : i = j := f.symm.injective he
      subst hij'
      exact (lt_iff_le_not_ge.mp hji).2 (le_refl _)
    refine ⟨f.symm i, f.symm j, hne, ?_⟩
    rintro x ⟨hxf, hxg⟩
    have h1 : x (f.symm i) ≤ x (f.symm j) := (mem_chamber.1 hxf).1 hij
    have h3 : x (f.symm j) ≤ x (f.symm i) := by
      have h3' := (mem_chamber.1 hxg).1 hji.le
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h3'
      exact h3'
    exact le_antisymm h1 h3

/-- The measure of a finite union of measurable sets of finite measure that meet pairwise in
null sets is the sum of their measures. -/
theorem measure_biUnion_finset_of_pairwise_null {ι : Type*} [DecidableEq ι] {T : Type*}
    [MeasurableSpace T] {μ : Measure T} (s : Finset ι) (C : ι → Set T)
    (hC : ∀ i, MeasurableSet (C i)) (_hfin : ∀ i, μ (C i) ≠ ∞)
    (hpair : ∀ i j, i ≠ j → μ (C i ∩ C j) = 0) :
    μ (⋃ i ∈ s, C i) = ∑ i ∈ s, μ (C i) := by
  classical
  -- the measure of the union adds up: induction on the finite set
  have key : ∀ s : Finset ι, (MeasurableSet (⋃ i ∈ s, C i) ∧
      μ (⋃ i ∈ s, C i) = ∑ i ∈ s, μ (C i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | insert a s ha ih =>
        obtain ⟨hmeas, hsum⟩ := ih
        have hsub : (⋃ i ∈ s, C i) ∩ C a ⊆ ⋃ j ∈ s, (C j ∩ C a) := by
          rintro x ⟨hx, hxa⟩
          simp only [Set.mem_iUnion₂] at hx ⊢
          obtain ⟨i, hi, hxi⟩ := hx
          exact ⟨i, hi, hxi, hxa⟩
        have hnull : μ ((⋃ i ∈ s, C i) ∩ C a) = 0 :=
          measure_mono_null hsub ((measure_biUnion_null_iff s.finite_toSet.countable).2
            (fun j (hj : j ∈ s) => hpair j a (fun he => ha (he ▸ hj))))
        have hU := measure_union_add_inter (μ := μ) (s := ⋃ x ∈ s, C x) (t := C a) (hC a)
        rw [hnull, add_zero] at hU
        refine ⟨?_, ?_⟩
        · rw [Finset.set_biUnion_insert]
          exact (hC a).union hmeas
        · rw [Finset.set_biUnion_insert, Set.union_comm, hU, Finset.sum_insert ha, ← hsum]
          ac_rfl
  exact (key s).2

section Volume

variable {X : Type*} [Fintype X]

/-- **Stanley's identity**: the volume of the order polytope of a finite poset is the number of
its linear extensions over the factorial of its number of labels. -/
theorem volume_orderPolytope_eq [DecidableEq X] [PartialOrder X] :
    (volume (orderPolytope (X := X) (fun a b : X => a ≤ b))).toReal
      = ((Nat.card (LinearExtensions X (fun a b : X => a ≤ b)) : ℕ) : ℝ) / ((Fintype.card X).factorial : ℝ) := by
  classical
  have hpair : ∀ f ∈ (Finset.univ : Finset (LinearExtensions X (fun a b : X => a ≤ b))), ∀ g ∈ Finset.univ,
      f ≠ g → volume (chamber f.1 ∩ chamber g.1) = 0 := by
    intro f _ g _ hfg
    obtain ⟨a, b, hab, hsub⟩ := chamber_inter_subset (fun he => hfg (Subtype.ext he))
    exact measure_mono_null hsub (volume_hyperplane a b hab)
  have hsum : volume (⋃ f ∈ (Finset.univ : Finset (LinearExtensions X (fun a b : X => a ≤ b))), chamber f.1)
      = ∑ f ∈ (Finset.univ : Finset (LinearExtensions X (fun a b : X => a ≤ b))), volume (chamber f.1) :=
    measure_biUnion_finset_of_pairwise_null _ _
      (fun f : LinearExtensions X (fun a b : X => a ≤ b) => measurableSet_chamber f.1)
      (fun f => by rw [volume_chamber f.1]; exact ENNReal.ofReal_ne_top)
      (fun f g hfg => by
        obtain ⟨a, b, hab, hsub⟩ := chamber_inter_subset (f := f.1) (g := g.1)
          (fun he => hfg (Subtype.ext he))
        exact measure_mono_null hsub (volume_hyperplane a b hab))
  have hv : volume (⋃ f ∈ (Finset.univ : Finset (LinearExtensions X (fun a b : X => a ≤ b))), chamber f.1)
      = ((Nat.card (LinearExtensions X (fun a b : X => a ≤ b)) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (((Fintype.card X).factorial : ℕ) : ℝ)⁻¹ := by
    rw [hsum]
    simp_rw [volume_chamber]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [orderPolytope_eq_iUnion_biUnion, hv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), div_eq_mul_inv]

end Volume

end Chambers

/-! ### The oracle poset -/

section Oracle

variable {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E]

omit [DecidableEq E] in
/-- Stanley's identity for the oracle poset: the number of its linear extensions is `n!` times
the volume of its order polytope. -/
theorem oracle_stanleyIdentity (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ)
    (p : ℕ) (hd : ∀ e, 0 < d e) (hfwd : Cut.Forward src dst) :
    OracleResidue.StanleyIdentity src dst d T p (OracleResidue.oracleVolume src dst d T p) := by
  classical
  have hlt : ∀ e j, dst e = some j → src e < j := by
    intro e j hj
    have h := hfwd e
    rw [Cut.dstNode_eq_castSucc.2 hj] at h
    exact Fin.lt_def.mp h
  have hpo := oracleLe_partialOrder src dst (starLeaves d) (dummyLeaves p T dst d) hlt
  have hgen := @volume_orderPolytope_eq (Oracle p T dst d) _ _
    (PartialOrder.mk (toPreorder := Preorder.mk
      (toLE := ⟨oracleLe src dst (starLeaves d) (dummyLeaves p T dst d)⟩)
      (toLT := ⟨fun a b => oracleLe src dst (starLeaves d) (dummyLeaves p T dst d) a b ∧
        ¬ oracleLe src dst (starLeaves d) (dummyLeaves p T dst d) b a⟩)
      (le_refl := fun a => hpo.refl a) (le_trans := fun a b c hab hbc => hpo.trans a b c hab hbc))
      (le_antisymm := fun a b hab hba => hpo.antisymm a b hab hba))
  have hvol := volume_oraclePolytope src dst d T p hd hfwd
  have hgen' : (volume (orderPolytope (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d)))).toReal
      = ((Nat.card (LinearExtensions (Oracle p T dst d)
          (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d))) : ℕ) : ℝ)
        / ((Fintype.card (Oracle p T dst d)).factorial : ℝ) := hgen
  have key : ((Nat.card (LinearExtensions (Oracle p T dst d)
      (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d))) : ℕ) : ℝ)
      / ((Fintype.card (Oracle p T dst d)).factorial : ℝ)
      = ((OracleResidue.oracleVolume src dst d T p : ℚ) : ℝ) := by
    rw [← hvol]
    exact hgen'.symm
  have hdiv : ((Nat.card (LinearExtensions (Oracle p T dst d)
      (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d))) : ℕ) : ℝ)
      = ((Fintype.card (Oracle p T dst d)).factorial : ℝ) *
        ((OracleResidue.oracleVolume src dst d T p : ℚ) : ℝ) := by
    have h1 : ((Nat.card (LinearExtensions (Oracle p T dst d)
        (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d))) : ℕ) : ℝ)
        = ((Nat.card (LinearExtensions (Oracle p T dst d)
            (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d))) : ℕ) : ℝ) /
          ((Fintype.card (Oracle p T dst d)).factorial : ℝ) *
            ((Fintype.card (Oracle p T dst d)).factorial : ℝ) :=
      (div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero _)).symm
    rw [key, mul_comm] at h1
    exact h1
  unfold OracleResidue.StanleyIdentity OracleResidue.extensionCount
  refine Rat.cast_injective (α := ℝ) ?_
  rw [Rat.cast_mul]
  exact_mod_cast hdiv

/-- **The one-query oracle residue.**  For forward items under the hypotheses of Theorems B and
C, `K!` times the product of the item sizes times the number of linear extensions reduces
modulo `p` to `u` times the signed number of conserving subsets, where `n! = p ^ K * u`. -/
theorem oracleResidue (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ)
    [Fact p.Prime] (hpT : 0 ≤ T) (hKp : K < p) (hK : 0 < K)
    (hp : T + 1 + ∑ e ∈ Finset.univ, ((d e) : ℤ) < (p : ℤ)) (hd : ∀ e, 0 < d e)
    (hfwd : Cut.Forward src dst) (hlo : T ≤ sinkMass dst d) (hhi : sinkMass dst d < T + (p : ℤ)) :
    ∃ u : ℕ, (Fintype.card (Oracle p T dst d)).factorial = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
      IntervalPrimeFilter.Reduces p ((K.factorial : ℚ) * (sizeProduct d) *
          ((extensionCount src dst d T p : ℕ) : ℚ))
        ((u : ZMod p) * signedCount src dst d T) :=
  OracleResidue.extensionCount_residue_of_stanley src dst d T p hpT hKp hK hp hd hfwd hlo hhi
    (oracle_stanleyIdentity src dst d T p hd hfwd)

omit [DecidableEq E] in
/-- Reading the residue: the number of linear extensions modulo `p` is the signed count times
the units `(K! · ∏ d)⁻¹` and `u`. -/
theorem oracleResidue_zmod (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ)
    (p : ℕ) [Fact p.Prime] (hpT : 0 ≤ T) (hKp : K < p) (hK : 0 < K)
    (hp : T + 1 + ∑ e ∈ Finset.univ, ((d e) : ℤ) < (p : ℤ)) (hd : ∀ e, 0 < d e)
    (hfwd : Cut.Forward src dst) (hlo : T ≤ sinkMass dst d) (hhi : sinkMass dst d < T + (p : ℤ)) :
    ∃ u : ℕ, (Fintype.card (Oracle p T dst d)).factorial = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
      ((extensionCount src dst d T p : ℕ) : ZMod p)
        = (((K.factorial * (∏ e, d e) : ℕ) : ZMod p))⁻¹ * (u : ZMod p) *
            (signedCount src dst d T : ZMod p) :=
  OracleResidue.extensionCount_zmod_of_stanley src dst d T p hpT hKp hK hp hd hfwd hlo hhi
    (oracle_stanleyIdentity src dst d T p hd hfwd)

end Oracle

end HasseStarForest.StanleyIdentity
