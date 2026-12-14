import MathProofs.PosetSharedMiddle.ACPP.MixedVolumeMatrix

/-!
# Simple-polytope refinement and the general Alexandrov–Fenchel inequality

This file bridges the gap from simple strongly isomorphic polytopes (`MixedVolumeMatrix.lean`) to
arbitrary strongly isomorphic polytopes, discharging `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`
and hence proving `Headline` unconditionally.

## Proof outline

1. **Facet-span duality (`span_faceFacets_eq_orth`)**: for any polytope `K ⊂ ℝⁿ` (`n ≥ 1`) with
   `0 ∈ interior K` and any face `E = normalFace K u` (`u ≠ 0`), the unit facet normals
   `A(E) := {f ∈ facetNormals ⊤ n K | E ⊆ normalFace K f}` span the orthogonal complement
   `(vectorSpan ℝ E)⊥`, and every relative interior point `p ∈ relint(E)` satisfies strict slack
   `f ⬝ᵥ p < h_K(f)` for all `f ∈ facetNormals ⊤ n K \ A(E)`.
2. **Simple refinement of a single polytope (`exists_simple_refinement`)**: given `K ⊂ ℝⁿ` with
   `0 ∈ interior K`, perturb its support vector `b₀ f = h_K(f)` on `F = facetNormals ⊤ n K` to
   `b f = b₀ f + v f` by a tiny generic vector `v` avoiding the finitely many hyperplanes
   `f₀ ⬝ᵥ sol_B (b₀ + v) = b₀ f₀ + v f₀` (`B ⊆ F` an `n`-element basis, `f₀ ∈ F \ B`). Then
   `S := {x | ∀ f ∈ F, f ⬝ᵥ x ≤ b f}` is a simple polytope with `0 ∈ interior S` satisfying
   `vectorSpan ℝ (normalFace K u) ≤ vectorSpan ℝ (normalFace S u)` for every direction `u`.
3. **Simultaneous Minkowski smoothing (`mixedVolume_mul_le_sq_of_stronglyIsomorphic_centered`)**:
   for any strongly isomorphic polytopes `K, L ⊂ ℝⁿ` (`n ≥ 2`) with `0 ∈ interior K`, `0 ∈ interior L`,
   take a simple refinement `S` of `K`. For every `t > 0`, `K + t • S` and `L + t • S` are both
   strongly isomorphic to the simple polytope `S` (because `vectorSpan (F(K, u)) = vectorSpan (F(L, u))
   ≤ vectorSpan (F(S, u))`), so `alexandrovFenchel_simple` applies to `(K + t • S, L + t • S)` with
   simple reference polytope `S`. By multilinearity of `multiMixedVolume`, `t ↦ mixedVolume (K + t • S)
   (L + t • S) j` is a polynomial in `t ≥ 0` with constant term `mixedVolume K L j`; letting `t → 0⁺`
   yields `mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2`.
4. **Discharge (`alexandrovFenchelMixedVolumeInnerLowerUnitVolume`)**: directly proves
   `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`.
-/

namespace PosetSharedMiddle

open MeasureTheory Set Filter Topology
open scoped Pointwise Classical

/-! ### Orthogonal complement and facet-span duality -/

section OrthAndFaces

/-- The dot-product orthogonal complement of a submodule `V ≤ ℝⁿ`. -/
def orthSubspace {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {z : Fin n → ℝ | ∀ w ∈ V, z ⬝ᵥ w = 0}
  add_mem' := fun ha hb w hw => by rw [add_dotProduct, ha w hw, hb w hw, add_zero]
  zero_mem' := fun w _ => zero_dotProduct w
  smul_mem' := fun c _ ha w hw => by rw [smul_dotProduct, smul_eq_mul, ha w hw, mul_zero]

theorem mem_orthSubspace {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {z : Fin n → ℝ} :
    z ∈ orthSubspace V ↔ ∀ w ∈ V, z ⬝ᵥ w = 0 := Iff.rfl

theorem orthSubspace_antitone {n : ℕ} {V₁ V₂ : Submodule ℝ (Fin n → ℝ)} (h : V₁ ≤ V₂) :
    orthSubspace V₂ ≤ orthSubspace V₁ :=
  fun _ hz w hw => hz w (h hw)

theorem orthSubspace_orthSubspace {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) :
    orthSubspace (orthSubspace V) = V := by
  apply le_antisymm
  · obtain ⟨f⟩ := exists_orthonormalFrame V rfl
    intro x hx
    set r := x - f.embed (f.coord x)
    have hr_orth : r ∈ orthSubspace V := fun w hw => by
      rw [dotProduct_comm]
      exact f.sub_embed_coord_orth x hw
    have hr0 : r ⬝ᵥ r = 0 := by
      have h1 : x ⬝ᵥ r = 0 := hx r hr_orth
      have h2 : f.embed (f.coord x) ⬝ᵥ r = 0 := by
        rw [dotProduct_comm]
        exact hr_orth (f.embed (f.coord x)) (f.embed_mem _)
      rw [show r = x - f.embed (f.coord x) from rfl, sub_dotProduct, h1, h2, sub_zero]
    have hr_eq : r = 0 := by
      ext i
      by_contra hi
      have hpos : 0 < r ⬝ᵥ r := Finset.sum_pos' (fun j _ => mul_self_nonneg (r j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      linarith
    have hx_eq : x = f.embed (f.coord x) := sub_eq_zero.mp hr_eq
    rw [hx_eq]
    exact f.embed_mem _
  · intro w hw z hz
    rw [dotProduct_comm]
    exact hz w hw

/-- Orthogonal decomposition `x = x_V + x_⊥` with `x_V ∈ V` and `x_⊥ ∈ orthSubspace V`. -/
theorem decomp_orthSubspace {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∃ xV xO : Fin n → ℝ, xV ∈ V ∧ xO ∈ orthSubspace V ∧ x = xV + xO := by
  obtain ⟨f⟩ := exists_orthonormalFrame V rfl
  refine ⟨f.embed (f.coord x), x - f.embed (f.coord x), f.embed_mem _, fun w hw => ?_, by abel⟩
  rw [dotProduct_comm]
  exact f.sub_embed_coord_orth x hw

/-- The facet normals of `K` whose facets contain the face `E`. -/
noncomputable def faceFacets {n : ℕ} (K E : Set (Fin n → ℝ)) : Finset (Fin n → ℝ) :=
  (facetNormals (⊤ : Submodule ℝ (Fin n → ℝ)) n K).filter (fun f => E ⊆ normalFace K f)

/-- If `x` lies in the relative interior of a polytope `E` in `V` (`vectorSpan ℝ E = V`) and `f`
achieves its maximum on `E` at `x`, then `f` is constant on `E`. -/
theorem dotProduct_eq_of_memRelInt_isMax {n m : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
    {E : Set (Fin n → ℝ)} (hE : IsFullPolytopeIn V m E) {x : Fin n → ℝ} (hxE : x ∈ E)
    (hxInt : MemRelInt V hE.2.2 E x) {f : Fin n → ℝ} (hmax : ∀ y ∈ E, f ⬝ᵥ y ≤ f ⬝ᵥ x) :
    ∀ y ∈ E, f ⬝ᵥ y = f ⬝ᵥ x := by
  obtain ⟨fr⟩ := exists_orthonormalFrame V hE.2.2
  have hfx : fr.coord x ∈ interior (fr.coord '' E) := (memRelInt_iff_of_frame hE.2.2 fr).mp hxInt
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp isOpen_interior (fr.coord x) hfx
  have hE_inj : Set.InjOn fr.coord E := fun a ha b hb hab => by
    have hdiff : a - b ∈ V := hE.2.1 ▸ vsub_mem_vectorSpan ℝ ha hb
    have h0 : fr.coord (a - b) = 0 := by rw [map_sub, hab, sub_self]
    exact sub_eq_zero.mp ((fr.coord_eq_zero_iff hdiff).mp h0)
  intro y hyE
  apply le_antisymm (hmax y hyE)
  by_cases hxy : y = x
  · rw [hxy]
  · set d := fr.coord (y - x)
    have hdne : d ≠ 0 := fun h0 =>
      hxy (hE_inj hyE hxE (sub_eq_zero.mp (by rw [← map_sub]; exact h0)))
    set t : ℝ := r / (2 * ‖d‖)
    have htpos : 0 < t := div_pos hrpos (mul_pos two_pos (norm_pos_iff.mpr hdne))
    have hmem_ball : fr.coord x - t • d ∈ Metric.ball (fr.coord x) r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos htpos]
      have hnd : ‖d‖ ≠ 0 := (norm_pos_iff.mpr hdne).ne'
      have hcalc : t * ‖d‖ = r / 2 := by dsimp only [t]; field_simp [hnd]
      linarith
    obtain ⟨z, hzE, hfz⟩ := interior_subset (hrball hmem_ball)
    have hz_eq : z = x - t • (y - x) := by
      have hdiff1 : z - x ∈ V := hE.2.1 ▸ vsub_mem_vectorSpan ℝ hzE hxE
      have hdiff2 : -(t • (y - x)) ∈ V := V.neg_mem (V.smul_mem t (hE.2.1 ▸ vsub_mem_vectorSpan ℝ hyE hxE))
      have hcoord : fr.coord (z - x) = fr.coord (-(t • (y - x))) := by
        rw [map_sub, hfz, map_neg, map_smul]
        abel
      have h1 := fr.coord_injOn hdiff1 hdiff2 hcoord
      have h2 := congrArg (fun w => w + x) h1
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h2
    have hzle := hmax z hzE
    rw [hz_eq, dotProduct_sub, dotProduct_smul, dotProduct_sub, smul_eq_mul] at hzle
    nlinarith

/-- **Facet-span duality (`Lemma A`)**: for a polytope `K ⊂ ℝⁿ` (`n ≥ 1`) with `0 ∈ interior K`
and any nonzero `u`, let `E = normalFace K u` and `V = vectorSpan ℝ E`. Then:
1. every relative interior point `p ∈ relint_V(E)` has `f ⬝ᵥ p < support K f` for every
   `f ∈ facetNormals ⊤ n K \ faceFacets K E`;
2. `Submodule.span ℝ (faceFacets K E : Set (Fin n → ℝ)) = orthSubspace V`. -/
theorem span_faceFacets_eq_orth {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℝ)}
    (hK : IsPolytope K) (h0 : (0 : Fin n → ℝ) ∈ interior K) {u : Fin n → ℝ} :
    let E := normalFace K u
    let V := vectorSpan ℝ E
    let F := facetNormals (⊤ : Submodule ℝ (Fin n → ℝ)) n K
    (∀ (hE : IsFullPolytopeIn V (Module.finrank ℝ V) E) (p : Fin n → ℝ),
      p ∈ E → MemRelInt V hE.2.2 E p → ∀ f ∈ F \ faceFacets K E, f ⬝ᵥ p < support K f) ∧
    Submodule.span ℝ (faceFacets K E : Set (Fin n → ℝ)) = orthSubspace V := by
  intro E V F
  have hKfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin n → ℝ)) n K := by
    refine ⟨hK, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hK.isConvexBody.2.2 hK.isConvexBody.1).mp ⟨0, h0⟩
  have hslack : ∀ (hE : IsFullPolytopeIn V (Module.finrank ℝ V) E) (p : Fin n → ℝ),
      p ∈ E → MemRelInt V hE.2.2 E p → ∀ f ∈ F \ faceFacets K E, f ⬝ᵥ p < support K f := by
    intro hE p hpE hpInt f hf
    have hfF : f ∈ F := (Finset.mem_sdiff.mp hf).1
    have hfNot : f ∉ faceFacets K E := (Finset.mem_sdiff.mp hf).2
    have hle : f ⬝ᵥ p ≤ support K f := le_support hK.isConvexBody.2.1 ((normalFace_subset K u) hpE)
    refine lt_of_le_of_ne hle fun heq => hfNot (Finset.mem_filter.mpr ⟨hfF, fun y hyE => ?_⟩)
    have hmax : ∀ z ∈ E, f ⬝ᵥ z ≤ f ⬝ᵥ p := fun z hzE =>
      (le_support hK.isConvexBody.2.1 ((normalFace_subset K u) hzE)).trans_eq heq.symm
    have hconst := dotProduct_eq_of_memRelInt_isMax hE hpE hpInt hmax y hyE
    refine ⟨(normalFace_subset K u) hyE, fun z hzK => ?_⟩
    rw [hconst, heq]
    exact le_support hK.isConvexBody.2.1 hzK
  refine ⟨hslack, ?_⟩
  have hle : Submodule.span ℝ (faceFacets K E : Set (Fin n → ℝ)) ≤ orthSubspace V := by
    rw [Submodule.span_le]
    intro f hf w hw
    have hsub : E ⊆ normalFace K f := (Finset.mem_filter.mp hf).2
    exact dotProduct_eq_zero_of_mem_vectorSpan
      (fun y hy => support_eq_of_mem_normalFace (hsub hy)) w hw
  refine le_antisymm hle ?_
  -- Show `orthSubspace (span (faceFacets K E)) ≤ V`, then apply `orthSubspace_antitone`.
  have hEfull : IsFullPolytopeIn V (Module.finrank ℝ V) E :=
    ⟨isPolytope_normalFace hK u, rfl, rfl⟩
  obtain ⟨p, hpE, hpInt⟩ := exists_memRelInt hEfull
  have horth_le : orthSubspace (Submodule.span ℝ (faceFacets K E : Set (Fin n → ℝ))) ≤ V := by
    intro w hw
    have hwA : ∀ f ∈ faceFacets K E, f ⬝ᵥ w = 0 := fun f hf => by
      rw [dotProduct_comm]
      exact hw f (Submodule.subset_span hf)
    have hpos_gap : ∀ f ∈ F \ faceFacets K E, 0 < (support K f - f ⬝ᵥ p) / (|f ⬝ᵥ w| + 1) :=
      fun f hf => div_pos (sub_pos.mpr (hslack hEfull p hpE hpInt f hf)) (by positivity)
    obtain ⟨t, htpos, htlt⟩ : ∃ t : ℝ, 0 < t ∧
        ∀ f ∈ F \ faceFacets K E, t < (support K f - f ⬝ᵥ p) / (|f ⬝ᵥ w| + 1) := by
      -- Inline finite positive lower bound
      have haux : ∀ s : Finset (Fin n → ℝ),
          (∀ f ∈ s, 0 < (support K f - f ⬝ᵥ p) / (|f ⬝ᵥ w| + 1)) →
          ∃ t : ℝ, 0 < t ∧ ∀ f ∈ s, t < (support K f - f ⬝ᵥ p) / (|f ⬝ᵥ w| + 1) := by
        intro s hs
        induction s using Finset.induction with
        | empty => exact ⟨1, zero_lt_one, fun _ h => (Finset.notMem_empty _ h).elim⟩
        | insert a s ha ih =>
            obtain ⟨t₀, ht₀, hle₀⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
            have ha' := hs a (Finset.mem_insert_self a s)
            refine ⟨min t₀ (((support K a - a ⬝ᵥ p) / (|a ⬝ᵥ w| + 1)) / 2),
              lt_min ht₀ (half_pos ha'), fun b hb => ?_⟩
            rcases Finset.mem_insert.mp hb with rfl | hbs
            · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha')
            · exact lt_of_le_of_lt (min_le_left _ _) (hle₀ b hbs)
      exact haux (F \ faceFacets K E) hpos_gap
    have hmemK : ∀ s : ℝ, |s| ≤ t → p + s • w ∈ K := by
      intro s hs
      rw [mem_iff_forall_facetNormals hKfull hn ((normalFace_subset K u) hpE) Submodule.mem_top]
      intro f hfF
      by_cases hfA : f ∈ faceFacets K E
      · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hwA f hfA, mul_zero, add_zero]
        exact le_support hK.isConvexBody.2.1 ((normalFace_subset K u) hpE)
      · have hfFA : f ∈ F \ faceFacets K E := Finset.mem_sdiff.mpr ⟨hfF, hfA⟩
        have hlt := htlt f hfFA
        rw [lt_div_iff₀ (by positivity)] at hlt
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have h1 : s * (f ⬝ᵥ w) ≤ |s| * |f ⬝ᵥ w| := by rw [← abs_mul]; exact le_abs_self _
        have h2 : |s| * |f ⬝ᵥ w| ≤ t * (|f ⬝ᵥ w| + 1) := by nlinarith [abs_nonneg (f ⬝ᵥ w)]
        linarith
    have hplus : p + t • w ∈ K := hmemK t (by rw [abs_of_pos htpos])
    have hminus : p + (-t) • w ∈ K := hmemK (-t) (by rw [abs_neg, abs_of_pos htpos])
    have hu1 : u ⬝ᵥ (p + t • w) ≤ u ⬝ᵥ p := hpE.2 _ hplus
    have hu2 : u ⬝ᵥ (p + (-t) • w) ≤ u ⬝ᵥ p := hpE.2 _ hminus
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hu1 hu2
    have huw : u ⬝ᵥ w = 0 := by nlinarith
    have hplusE : p + t • w ∈ E := by
      refine ⟨hplus, fun z hzK => ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, huw, mul_zero, add_zero]
      exact hpE.2 z hzK
    have htwV : t • w ∈ V := by
      have h := vsub_mem_vectorSpan ℝ hplusE hpE
      simpa [vsub_eq_sub] using h
    have hwV := Submodule.smul_mem _ t⁻¹ htwV
    rwa [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul] at hwV
  have h1 := orthSubspace_antitone horth_le
  rwa [orthSubspace_orthSubspace] at h1

end OrthAndFaces

/-! ### Subspace basis intersection solver -/

section SubspaceSolver

/-- Linear-system solver on a `k`-dimensional subspace `W ≤ ℝⁿ` attached to a `k`-element linearly
independent subset `B ⊆ W`. -/
private structure SubspaceBasis {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n → ℝ)) where
  dim : ℕ
  frame : OrthonormalFrame (m := dim) W
  equiv : Fin dim ≃ B
  evalEquiv : (Fin dim → ℝ) ≃ₗ[ℝ] (Fin dim → ℝ)
  evalEquiv_apply : ∀ y i, evalEquiv y i = (equiv i : Fin n → ℝ) ⬝ᵥ frame.embed y

private noncomputable def mkSubspaceBasis {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (B : Finset (Fin n → ℝ)) (hBW : ∀ f ∈ B, f ∈ W)
    (hcard : B.card = Module.finrank ℝ W)
    (hli : LinearIndependent ℝ (fun f : B => (f : Fin n → ℝ))) : SubspaceBasis W B := by
  let fr : OrthonormalFrame W := Classical.choice (exists_orthonormalFrame W rfl)
  set dim := Module.finrank ℝ W
  let e : Fin dim ≃ B := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  have hli' : LinearIndependent ℝ (fun i : Fin dim => (e i : Fin n → ℝ)) := hli.comp e e.injective
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin dim => (e i : Fin n → ℝ))) = W := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hBW _ (e i).2
    · rw [finrank_span_eq_card hli', Fintype.card_fin]
  let L : (Fin dim → ℝ) →ₗ[ℝ] (Fin dim → ℝ) :=
    { toFun := fun y i => (e i : Fin n → ℝ) ⬝ᵥ fr.embed y
      map_add' := fun y₁ y₂ => funext fun i => by rw [map_add, dotProduct_add]; rfl
      map_smul' := fun c y => funext fun i => by
        simp only [map_smul, dotProduct_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have horth : ∀ w ∈ W, w ⬝ᵥ fr.embed y = 0 := by
      intro w hw
      rw [← hspan] at hw
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
        rw [add_dotProduct, ha, hb, add_zero]) (fun c a _ ha => by
        rw [smul_dotProduct, ha, smul_zero]) hw
      rintro _ ⟨i, rfl⟩
      exact congrFun hy i
    have h0 := horth (fr.embed y) (fr.embed_mem y)
    rw [fr.dot_embed] at h0
    ext i
    by_contra hi
    have hpos : 0 < y ⬝ᵥ y := Finset.sum_pos' (fun j _ => mul_self_nonneg (y j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    linarith
  exact ⟨dim, fr, e, LinearEquiv.ofBijective L ⟨hLinj, LinearMap.injective_iff_surjective.mp hLinj⟩,
    fun _ _ => rfl⟩

private noncomputable def SubspaceBasis.sol {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {B : Finset (Fin n → ℝ)} (d : SubspaceBasis W B) (b : (Fin n → ℝ) → ℝ) : Fin n → ℝ :=
  d.frame.embed (d.evalEquiv.symm (fun i => b (d.equiv i : Fin n → ℝ)))

private theorem SubspaceBasis.sol_mem {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {B : Finset (Fin n → ℝ)} (d : SubspaceBasis W B) (b : (Fin n → ℝ) → ℝ) :
    d.sol b ∈ W :=
  d.frame.embed_mem _

private theorem SubspaceBasis.dot_sol {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {B : Finset (Fin n → ℝ)} (d : SubspaceBasis W B) (b : (Fin n → ℝ) → ℝ)
    {f : Fin n → ℝ} (hf : f ∈ B) :
    f ⬝ᵥ d.sol b = b f := by
  set i := d.equiv.symm ⟨f, hf⟩
  have hi : (d.equiv i : Fin n → ℝ) = f := by
    show (d.equiv (d.equiv.symm ⟨f, hf⟩) : Fin n → ℝ) = f
    simp
  rw [← hi, SubspaceBasis.sol, ← d.evalEquiv_apply, LinearEquiv.apply_symm_apply]

private theorem SubspaceBasis.eq_sol_of_forall_dot {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {B : Finset (Fin n → ℝ)} (d : SubspaceBasis W B) (b : (Fin n → ℝ) → ℝ)
    {x : Fin n → ℝ} (hxW : x ∈ W) (hx : ∀ f ∈ B, f ⬝ᵥ x = b f) :
    x = d.sol b := by
  have h1 : d.evalEquiv (d.frame.coord x) = fun i => b (d.equiv i : Fin n → ℝ) := by
    ext i
    rw [d.evalEquiv_apply, d.frame.embed_coord hxW]
    exact hx _ (d.equiv i).2
  have h2 : d.frame.coord x = d.evalEquiv.symm (fun i => b (d.equiv i : Fin n → ℝ)) := by
    rw [← h1, LinearEquiv.symm_apply_apply]
  rw [← d.frame.embed_coord hxW, h2]
  rfl

private noncomputable def SubspaceBasis.lipConst {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {B : Finset (Fin n → ℝ)} (d : SubspaceBasis W B) (f : Fin n → ℝ) : ℝ :=
  ∑ i : Fin d.dim, |f ⬝ᵥ d.frame.embed (d.evalEquiv.symm (Pi.single i 1))|

private theorem SubspaceBasis.lipConst_nonneg {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {B : Finset (Fin n → ℝ)} (d : SubspaceBasis W B) (f : Fin n → ℝ) : 0 ≤ d.lipConst f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem SubspaceBasis.abs_dot_sol_sub_le {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {B : Finset (Fin n → ℝ)} (d : SubspaceBasis W B) (b₁ b₂ : (Fin n → ℝ) → ℝ)
    (f : Fin n → ℝ) {δ : ℝ} (hb : ∀ g ∈ B, |b₁ g - b₂ g| ≤ δ) :
    |f ⬝ᵥ (d.sol b₁ - d.sol b₂)| ≤ d.lipConst f * δ := by
  have hdiff : d.sol b₁ - d.sol b₂ =
      ∑ i : Fin d.dim,
        (b₁ (d.equiv i : Fin n → ℝ) - b₂ (d.equiv i : Fin n → ℝ)) •
          d.frame.embed (d.evalEquiv.symm (Pi.single i 1)) := by
    rw [SubspaceBasis.sol, SubspaceBasis.sol, ← map_sub, ← map_sub]
    have hvec : (fun i => b₁ (d.equiv i : Fin n → ℝ)) - (fun i => b₂ (d.equiv i : Fin n → ℝ)) =
        ∑ i : Fin d.dim, (b₁ (d.equiv i : Fin n → ℝ) - b₂ (d.equiv i : Fin n → ℝ)) •
          Pi.single i (1 : ℝ) := by
      ext j
      rw [Pi.sub_apply, Finset.sum_apply]
      simp [Pi.single_apply]
    rw [hvec, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]
  rw [hdiff, dotProduct_sum]
  calc |∑ i : Fin d.dim, f ⬝ᵥ ((b₁ (d.equiv i : Fin n → ℝ) - b₂ (d.equiv i : Fin n → ℝ)) •
          d.frame.embed (d.evalEquiv.symm (Pi.single i 1)))|
      ≤ ∑ i : Fin d.dim, |f ⬝ᵥ ((b₁ (d.equiv i : Fin n → ℝ) - b₂ (d.equiv i : Fin n → ℝ)) •
          d.frame.embed (d.evalEquiv.symm (Pi.single i 1)))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d.dim, |b₁ (d.equiv i : Fin n → ℝ) - b₂ (d.equiv i : Fin n → ℝ)| *
          |f ⬝ᵥ d.frame.embed (d.evalEquiv.symm (Pi.single i 1))| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dotProduct_smul, smul_eq_mul, abs_mul]
    _ ≤ ∑ i : Fin d.dim, δ * |f ⬝ᵥ d.frame.embed (d.evalEquiv.symm (Pi.single i 1))| :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb _ (d.equiv i).2) (abs_nonneg _)
    _ = d.lipConst f * δ := by rw [← Finset.mul_sum, mul_comm]; rfl

/-- Any finite spanning subset `A` of a submodule `W ≤ ℝⁿ` contains a basis of `W`. -/
private theorem exists_subset_basis_in_submodule {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {A : Finset (Fin n → ℝ)} (hAW : ∀ f ∈ A, f ∈ W)
    (hspan : Submodule.span ℝ (A : Set (Fin n → ℝ)) = W) :
    ∃ B : Finset (Fin n → ℝ), B ⊆ A ∧ B.card = Module.finrank ℝ W ∧
      LinearIndependent ℝ (fun f : B => (f : Fin n → ℝ)) := by
  obtain ⟨s, hsA, hspan_s, hli_s⟩ := exists_linearIndependent ℝ (A : Set (Fin n → ℝ))
  have hsfin : s.Finite := A.finite_toSet.subset hsA
  set B : Finset (Fin n → ℝ) := hsfin.toFinset
  have hBcoe : (B : Set (Fin n → ℝ)) = s := hsfin.coe_toFinset
  have hBA : B ⊆ A := fun x hx => hsA (hBcoe ▸ hx)
  have hliB : LinearIndependent ℝ (fun f : B => (f : Fin n → ℝ)) := by
    let e : B ≃ s := Equiv.subtypeEquivRight fun x => by rw [← hBcoe, Finset.mem_coe]
    exact hli_s.comp e e.injective
  have hBspan : Submodule.span ℝ (B : Set (Fin n → ℝ)) = W := by
    rw [hBcoe, hspan_s, hspan]
  have hBcard : B.card = Module.finrank ℝ W := by
    have h1 := finrank_span_eq_card hliB
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hBspan] at h1
    simpa [Fintype.card_coe] using h1.symm
  have _ := hAW
  exact ⟨B, hBA, hBcard, hliB⟩

/-- Helper: finite family of strictly positive reals has a strictly positive strict lower bound. -/
private theorem exists_pos_lt_finset {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε < f a := by
  induction s using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert a s ha ih =>
      obtain ⟨ε, hε, hle⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
      have hfa := hf a (Finset.mem_insert_self a s)
      refine ⟨min ε (f a / 2), lt_min hε (half_pos hfa), fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hfa)
      · exact lt_of_le_of_lt (min_le_left _ _) (hle b hbs)

/-- Helper: finite intersection of open dense sets in a topological space is open and dense. -/
private theorem isOpen_and_dense_finset_biInter {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (U : α → Set X) (hU : ∀ a ∈ s, IsOpen (U a) ∧ Dense (U a)) :
    IsOpen (⋂ a ∈ s, U a) ∧ Dense (⋂ a ∈ s, U a) := by
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
      exact ⟨isOpen_univ, dense_univ⟩
  | insert a s ha ih =>
      simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
      obtain ⟨hoA, hdA⟩ := hU a (Finset.mem_insert_self a s)
      obtain ⟨hoB, hdB⟩ := ih fun b hb => hU b (Finset.mem_insert_of_mem hb)
      refine ⟨hoA.inter hoB, dense_iff_inter_open.mpr fun V hVo hVne => ?_⟩
      obtain ⟨x, hxV, hxA⟩ := hdA.inter_open_nonempty V hVo hVne
      obtain ⟨y, ⟨hyV, hyA⟩, hyB⟩ := hdB.inter_open_nonempty (V ∩ U a) (hVo.inter hoA) ⟨x, hxV, hxA⟩
      exact ⟨y, hyV, hyA, hyB⟩

/-- Complement of a nontrivial affine hyperplane `{v : ι → ℝ | φ v = r}` (`φ` linear, `φ ≠ 0`) is
open and dense. -/
private theorem isOpen_and_dense_linear_ne {ι : Type*} [Fintype ι]
    (φ : (ι → ℝ) →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (r : ℝ) :
    IsOpen {v : ι → ℝ | φ v ≠ r} ∧ Dense {v : ι → ℝ | φ v ≠ r} := by
  have hcont : Continuous φ := φ.continuous_of_finiteDimensional
  refine ⟨isOpen_ne_fun hcont continuous_const, Metric.dense_iff.mpr fun y ε hε => ?_⟩
  by_cases hy : φ y ≠ r
  · exact ⟨y, Metric.mem_ball_self hε, hy⟩
  · push Not at hy
    obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, φ w ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ (LinearMap.ext hall)
    set t : ℝ := ε / (2 * (‖w‖ + 1)) with ht_def
    have htpos : 0 < t := div_pos hε (by positivity)
    refine ⟨y + t • w, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos htpos]
      rw [ht_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w]
    · show φ (y + t • w) ≠ r
      rw [map_add, map_smul, smul_eq_mul, hy]
      intro heq
      have h0 : t * φ w = 0 := by linarith
      exact hw ((mul_eq_zero.mp h0).resolve_left htpos.ne')

end SubspaceSolver

/-! ### Simple refinement of a single polytope -/

section SimpleRefinement

/-- Every facet normal of an H-polytope `S = {x | ∀ f ∈ F, f ⬝ᵥ x ≤ b f}` (with `F` unit vectors,
`IsPolytope S`, `0 ∈ interior S`) belongs to `F` and satisfies `support S w = b w`. -/
private theorem facetNormals_subset_of_hrep {n : ℕ} (hn : 1 ≤ n) {F : Finset (Fin n → ℝ)}
    (hFunit : ∀ f ∈ F, f ⬝ᵥ f = 1) (b : (Fin n → ℝ) → ℝ)
    {S : Set (Fin n → ℝ)} (hSeq : S = {x : Fin n → ℝ | ∀ f ∈ F, f ⬝ᵥ x ≤ b f})
    (hS : IsPolytope S) (hS0 : (0 : Fin n → ℝ) ∈ interior S)
    {w : Fin n → ℝ} (hw : w ∈ facetNormals (⊤ : Submodule ℝ (Fin n → ℝ)) n S) :
    w ∈ F ∧ support S w = b w := by
  have hSfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin n → ℝ)) n S := by
    refine ⟨hS, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hS.isConvexBody.2.2 hS.isConvexBody.1).mp ⟨0, hS0⟩
  have hGfull := isFullPolytopeIn_facet hSfull hn hw
  obtain ⟨x₀, hx₀G, hx₀Int⟩ := exists_memRelInt hGfull
  have hx₀notInt : x₀ ∉ interior S := by
    intro hx₀i
    have hw0 := facetNormals_ne_zero hSfull hn hw
    have hpos := support_pos_of_mem_interior (hS.add_singleton (-x₀)).isConvexBody.2.1
      (hS.add_singleton (-x₀)).isConvexBody.1 (zero_mem_interior_add_singleton hx₀i) hw0
    rw [support_add_singleton hS.isConvexBody.2.1 hS.isConvexBody.1, dotProduct_neg,
      support_eq_of_mem_normalFace hx₀G] at hpos
    linarith
  -- Some constraint `f ∈ F` must be tight at `x₀`; otherwise `x₀` would lie in `interior S`.
  have hex : ∃ f ∈ F, f ⬝ᵥ x₀ = b f := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ f ∈ F, f ⬝ᵥ x₀ < b f := fun f hf =>
      lt_of_le_of_ne ((hSeq ▸ (normalFace_subset S w) hx₀G) f hf) (hnone f hf)
    let U : Set (Fin n → ℝ) := ⋂ f ∈ F, {x : Fin n → ℝ | f ⬝ᵥ x < b f}
    have hUopen : IsOpen U := isOpen_biInter_finset fun f _ => by
      have hc : Continuous fun x : Fin n → ℝ => f ⬝ᵥ x := by simp only [dotProduct]; fun_prop
      exact isOpen_lt hc continuous_const
    have hUsub : U ⊆ S := by
      intro x hx
      rw [hSeq]
      intro f hf
      exact (Set.mem_iInter₂.mp hx f hf).le
    have hx₀U : x₀ ∈ U := Set.mem_iInter₂.mpr fun f hf => hlt f hf
    exact hx₀notInt (interior_mono hUsub (hUopen.interior_eq.symm ▸ hx₀U))
  obtain ⟨f, hfF, hfx₀⟩ := hex
  have hfmax : ∀ y ∈ normalFace S w, f ⬝ᵥ y ≤ f ⬝ᵥ x₀ := fun y hy => by
    rw [hfx₀]
    exact (hSeq ▸ (normalFace_subset S w) hy) f hfF
  have hfconst := dotProduct_eq_of_memRelInt_isMax hGfull hx₀G hx₀Int hfmax
  have hGsubF : normalFace S w ⊆ normalFace S f := fun y hy => by
    refine ⟨(normalFace_subset S w) hy, fun z hzS => ?_⟩
    rw [hfconst y hy, hfx₀]
    exact (hSeq ▸ hzS) f hfF
  have hf0 : f ≠ 0 := fun h0 => by have := hFunit f hfF; rw [h0, dotProduct_zero] at this; norm_num at this
  have hfdim_le : Module.finrank ℝ (vectorSpan ℝ (normalFace S f)) ≤ n - 1 := by
    simpa [Fintype.card_fin] using finrank_vectorSpan_le_of_hyperplane hf0
      (fun y hy => support_eq_of_mem_normalFace hy)
  have hfdim_ge : n - 1 ≤ Module.finrank ℝ (vectorSpan ℝ (normalFace S f)) := by
    have h1 := Submodule.finrank_mono (vectorSpan_subset hGsubF)
    rw [((mem_facetNormals hSfull hn).mp hw).2.2] at h1
    exact h1
  have hfdim : Module.finrank ℝ (vectorSpan ℝ (normalFace S f)) = n - 1 :=
    le_antisymm hfdim_le hfdim_ge
  -- `normalFace S w = normalFace S f` because both are facets with `normalFace S w ⊆ normalFace S f`!
  -- In fact, `vectorSpan (normalFace S w) = vectorSpan (normalFace S f)`, so `f` and `w` are
  -- orthogonal to the same hyperplane, and both maximize at `x₀` while `< support` at `0`!
  have hvspan_eq : vectorSpan ℝ (normalFace S w) = vectorSpan ℝ (normalFace S f) :=
    Submodule.eq_of_le_of_finrank_eq (vectorSpan_subset hGsubF)
      (by rw [((mem_facetNormals hSfull hn).mp hw).2.2, hfdim])
  have hwinfo := (mem_facetNormals hSfull hn).mp hw
  have hwf : w = f := by
    -- Both `w` and `f` lie in `orthSubspace (vectorSpan (normalFace S w))` (1-dim!).
    have hw_orth : w ∈ orthSubspace (vectorSpan ℝ (normalFace S w)) := fun z hz =>
      dotProduct_eq_zero_of_mem_vectorSpan (fun y hy => support_eq_of_mem_normalFace hy) z hz
    have hf_orth : f ∈ orthSubspace (vectorSpan ℝ (normalFace S w)) := fun z hz => by
      rw [hvspan_eq] at hz
      exact dotProduct_eq_zero_of_mem_vectorSpan (fun y hy => support_eq_of_mem_normalFace hy) z hz
    -- Any vector `z` in `orthSubspace (facetSubspace ⊤ w)` is a multiple of `w`:
    have hf_mul : f = (w ⬝ᵥ f) • w := by
      set r := f - (w ⬝ᵥ f) • w
      have hrw : w ⬝ᵥ r = 0 := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hwinfo.2.1, mul_one, sub_self]
      have hrV : r ∈ vectorSpan ℝ (normalFace S w) := by
        rw [hGfull.2.1]
        exact ⟨Submodule.mem_top, hrw⟩
      have hrf : f ⬝ᵥ r = 0 := hf_orth r hrV
      have hrr : r ⬝ᵥ r = 0 := by
        rw [show r = f - (w ⬝ᵥ f) • w from rfl, sub_dotProduct, smul_dotProduct, smul_eq_mul,
          hrf, hrw, mul_zero, sub_zero]
      have hr0 : r = 0 := by
        ext i
        by_contra hi
        have hpos : 0 < r ⬝ᵥ r := Finset.sum_pos' (fun j _ => mul_self_nonneg (r j))
          ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
        linarith
      exact sub_eq_zero.mp hr0
    have hwf_sq : (w ⬝ᵥ f) ^ 2 = 1 := by
      have h1 : f ⬝ᵥ f = (w ⬝ᵥ f) ^ 2 * (w ⬝ᵥ w) := by
        conv_lhs => rw [hf_mul]
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [hFunit f hfF, hwinfo.2.1, mul_one] at h1
      exact h1.symm
    have hwf_pos : 0 < w ⬝ᵥ f := by
      have hfx_pos : 0 < f ⬝ᵥ x₀ := by
        rw [support_eq_of_mem_normalFace (hGsubF hx₀G)]
        exact support_pos_of_mem_interior hS.isConvexBody.2.1 hS.isConvexBody.1 hS0 hf0
      have hwx_pos : 0 < w ⬝ᵥ x₀ := by
        rw [support_eq_of_mem_normalFace hx₀G]
        exact support_pos_of_mem_interior hS.isConvexBody.2.1 hS.isConvexBody.1 hS0
          (facetNormals_ne_zero hSfull hn hw)
      have hdot : f ⬝ᵥ x₀ = (w ⬝ᵥ f) * (w ⬝ᵥ x₀) := by
        conv_lhs => rw [hf_mul]
        rw [smul_dotProduct, smul_eq_mul]
      nlinarith
    have hwf1 : w ⬝ᵥ f = 1 := (sq_eq_one_iff.mp hwf_sq).resolve_right (by linarith)
    rw [hf_mul, hwf1, one_smul]
  subst hwf
  refine ⟨hfF, ?_⟩
  rw [← hfx₀]
  exact (support_eq_of_mem_normalFace hx₀G).symm

/-- **Simple refinement of a single polytope**: for every polytope `K ⊂ ℝⁿ` (`n ≥ 1`) with
`0 ∈ interior K`, there exists a **simple** polytope `S ⊂ ℝⁿ` with `0 ∈ interior S` such that
`vectorSpan ℝ (normalFace K u) ≤ vectorSpan ℝ (normalFace S u)` for every direction `u`. -/
theorem exists_simple_refinement {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℝ)}
    (hK : IsPolytope K) (h0 : (0 : Fin n → ℝ) ∈ interior K) :
    ∃ S : Set (Fin n → ℝ), IsPolytope S ∧ (0 : Fin n → ℝ) ∈ interior S ∧
      IsSimpleIn (⊤ : Submodule ℝ (Fin n → ℝ)) n S ∧
      ∀ u : Fin n → ℝ, vectorSpan ℝ (normalFace K u) ≤ vectorSpan ℝ (normalFace S u) := by
  have hKfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin n → ℝ)) n K := by
    refine ⟨hK, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hK.isConvexBody.2.2 hK.isConvexBody.1).mp ⟨0, h0⟩
  have hK' := hK
  obtain ⟨Agen, hAfin, _, hKgen⟩ := hK'
  set Afin : Finset (Fin n → ℝ) := hAfin.toFinset
  have hAcoe : (Afin : Set (Fin n → ℝ)) = Agen := hAfin.coe_toFinset
  set F : Finset (Fin n → ℝ) := facetNormals (⊤ : Submodule ℝ (Fin n → ℝ)) n K
  set b₀ : (Fin n → ℝ) → ℝ := support K
  have hFunit : ∀ f ∈ F, f ⬝ᵥ f = 1 := fun f hf => ((mem_facetNormals hKfull hn).mp hf).2.1
  have hb₀_pos : ∀ f ∈ F, 0 < b₀ f := fun f hf =>
    support_pos_of_mem_interior hK.isConvexBody.2.1 hK.isConvexBody.1 h0
      (facetNormals_ne_zero hKfull hn hf)
  have hKeq : K = {x : Fin n → ℝ | ∀ f ∈ F, f ⬝ᵥ x ≤ b₀ f} := by
    ext x; simp only [Set.mem_ofPred_eq]
    exact mem_iff_forall_facetNormals hKfull hn (interior_subset h0) Submodule.mem_top
  -- Enumerate all proper face vertex-sets `A' ⊆ Afin` (faces `normalFace K u` with `u ≠ 0`).
  set Faces : Finset (Finset (Fin n → ℝ)) :=
    Afin.powerset.filter (fun A' =>
      ∃ u : Fin n → ℝ, u ≠ 0 ∧ normalFace K u = convexHull ℝ (A' : Set (Fin n → ℝ)))
  -- For each `A' ∈ Faces`, choose a witness `u`, relative interior point `p`, decomposition
  -- `p = pV + pO`, and all bases `B ⊆ faceFacets K E` of `orthSubspace (vectorSpan E)`.
  let faceOf : Faces → Set (Fin n → ℝ) := fun A' => convexHull ℝ (A'.1 : Set (Fin n → ℝ))
  let vspanOf : Faces → Submodule ℝ (Fin n → ℝ) := fun A' => vectorSpan ℝ (faceOf A')
  let orthOf : Faces → Submodule ℝ (Fin n → ℝ) := fun A' => orthSubspace (vspanOf A')
  let facetsOf : Faces → Finset (Fin n → ℝ) := fun A' => faceFacets K (faceOf A')
  have hface_data : ∀ A' : Faces,
      ∃ p pV pO : Fin n → ℝ, p ∈ faceOf A' ∧ pV ∈ vspanOf A' ∧ pO ∈ orthOf A' ∧
        p = pV + pO ∧ (∀ f ∈ F \ facetsOf A', f ⬝ᵥ p < b₀ f) ∧
        Submodule.span ℝ (facetsOf A' : Set (Fin n → ℝ)) = orthOf A' := by
    intro A'
    obtain ⟨u, _, huE⟩ := (Finset.mem_filter.mp A'.2).2
    have hEfull : IsFullPolytopeIn (vspanOf A') (Module.finrank ℝ (vspanOf A')) (faceOf A') :=
      ⟨by change IsPolytope (convexHull ℝ (A'.1 : Set (Fin n → ℝ))); rw [← huE]
          exact isPolytope_normalFace hK u, rfl, rfl⟩
    obtain ⟨p, hpE, hpInt⟩ := exists_memRelInt hEfull
    obtain ⟨pV, pO, hpV, hpO, hpEq⟩ := decomp_orthSubspace (vspanOf A') p
    have hdual := span_faceFacets_eq_orth hn hK h0 (u := u)
    rw [huE] at hdual
    exact ⟨p, pV, pO, hpE, hpV, hpO, hpEq, hdual.1 hEfull p hpE hpInt, hdual.2⟩
  choose pFace pVFace pOFace hpFace_mem hpVFace_mem hpOFace_mem hpFace_eq hpFace_slack
    hspan_face using hface_data
  -- Bases of `orthOf A'` inside `facetsOf A'`.
  let basesOf : Faces → Finset (Finset (Fin n → ℝ)) := fun A' =>
    (facetsOf A').powerset.filter (fun B =>
      B.card = Module.finrank ℝ (orthOf A') ∧
        LinearIndependent ℝ (fun f : B => (f : Fin n → ℝ)))
  let subBasisOf : (A' : Faces) → (B : basesOf A') → SubspaceBasis (orthOf A') B.1 :=
    fun A' B =>
      mkSubspaceBasis (orthOf A') B.1
        (fun f hf => by
          have h1 : f ∈ facetsOf A' := Finset.mem_powerset.mp (Finset.mem_filter.mp B.2).1 hf
          rw [← hspan_face A']
          exact Submodule.subset_span h1)
        (Finset.mem_filter.mp B.2).2.1 (Finset.mem_filter.mp B.2).2.2
  -- At `b₀`, `(subBasisOf A' B).sol b₀ = pOFace A'`.
  have hsol_b0 : ∀ (A' : Faces) (B : basesOf A'), (subBasisOf A' B).sol b₀ = pOFace A' := by
    intro A' B
    symm
    refine (subBasisOf A' B).eq_sol_of_forall_dot b₀ (hpOFace_mem A') fun f hfB => ?_
    have hfA : f ∈ facetsOf A' := Finset.mem_powerset.mp (Finset.mem_filter.mp B.2).1 hfB
    have hsub : faceOf A' ⊆ normalFace K f := (Finset.mem_filter.mp hfA).2
    have hfp : f ⬝ᵥ pFace A' = b₀ f := support_eq_of_mem_normalFace (hsub (hpFace_mem A'))
    have hfv : f ⬝ᵥ pVFace A' = 0 := by
      have hfO : f ∈ orthOf A' := hspan_face A' ▸ Submodule.subset_span hfA
      exact hfO (pVFace A') (hpVFace_mem A')
    rw [hpFace_eq A', dotProduct_add, hfv, zero_add] at hfp
    exact hfp
  -- Choose `ε > 0` uniformly small over all `f ∈ F` and all `(A', B, f)` slack margins.
  obtain ⟨ε₁, hε₁pos, hε₁lt⟩ := exists_pos_lt_finset F (fun f => b₀ f / 2)
    (fun f hf => half_pos (hb₀_pos f hf))
  let Triples : Finset (Σ A' : Faces, basesOf A' × (Fin n → ℝ)) :=
    Finset.univ.sigma fun A' => (Finset.univ : Finset (basesOf A')) ×ˢ (F \ facetsOf A')
  let margin : (Σ A' : Faces, basesOf A' × (Fin n → ℝ)) → ℝ := fun t =>
    (b₀ t.2.2 - t.2.2 ⬝ᵥ pFace t.1) / ((subBasisOf t.1 t.2.1).lipConst t.2.2 + 1)
  have hmargin_pos : ∀ t ∈ Triples, 0 < margin t := by
    intro t ht
    have hf : t.2.2 ∈ F \ facetsOf t.1 := (Finset.mem_product.mp (Finset.mem_sigma.mp ht).2).2
    exact div_pos (sub_pos.mpr (hpFace_slack t.1 t.2.2 hf))
      (by linarith [(subBasisOf t.1 t.2.1).lipConst_nonneg t.2.2])
  obtain ⟨ε₂, hε₂pos, hε₂lt⟩ := exists_pos_lt_finset Triples margin hmargin_pos
  set ε : ℝ := min ε₁ ε₂ with hε_def
  have hεpos : 0 < ε := lt_min hε₁pos hε₂pos
  -- Pick a generic perturbation `v : F → ℝ` with `|v f| < ε` avoiding all overdetermined
  -- `(n + 1)`-tuples `(B, f₀)` (`B ⊆ F` an `n`-element basis, `f₀ ∈ F \ B`).
  set ℬ_top : Finset (Finset (Fin n → ℝ)) :=
    F.powerset.filter (fun B =>
      B.card = n ∧ LinearIndependent ℝ (fun f : B => (f : Fin n → ℝ)))
  let topBasisOf : (B : ℬ_top) → SubspaceBasis (⊤ : Submodule ℝ (Fin n → ℝ)) B.1 := fun B =>
    mkSubspaceBasis ⊤ B.1 (fun _ _ => Submodule.mem_top)
      (by rw [finrank_top, finrank_fin_fun]; exact (Finset.mem_filter.mp B.2).2.1)
      (Finset.mem_filter.mp B.2).2.2
  let BadPairs : Finset (Σ B : ℬ_top, (Fin n → ℝ)) :=
    Finset.univ.sigma fun B => F \ B.1
  let badOpen : (Σ B : ℬ_top, (Fin n → ℝ)) → Set (F → ℝ) := fun p =>
    {w : F → ℝ |
      p.2 ⬝ᵥ (topBasisOf p.1).sol (fun g => if hg : g ∈ F then b₀ g + w ⟨g, hg⟩ else 0) ≠
        b₀ p.2 + if hp : p.2 ∈ F then w ⟨p.2, hp⟩ else 0}
  have hbadOpen : ∀ p ∈ BadPairs, IsOpen (badOpen p) ∧ Dense (badOpen p) := by
    intro p hp
    have hf0F : p.2 ∈ F := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).2).1
    have hf0NotB : p.2 ∉ p.1.1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).2).2
    have hBF : p.1.1 ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp p.1.2).1
    let d := topBasisOf p.1
    -- Express `p.2 ⬝ᵥ d.sol (b₀ + w) - w ⟨p.2, hf0F⟩` as `const + φ w` with `φ` linear and `φ ≠ 0`.
    let solLin : (F → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun w =>
          d.frame.embed (d.evalEquiv.symm (fun i => w ⟨(d.equiv i : Fin n → ℝ), hBF (d.equiv i).2⟩))
        map_add' := fun w₁ w₂ => by
          have h1 : (fun i => (w₁ + w₂) ⟨(d.equiv i : Fin n → ℝ), hBF (d.equiv i).2⟩) =
              (fun i => w₁ ⟨(d.equiv i : Fin n → ℝ), hBF (d.equiv i).2⟩) +
              (fun i => w₂ ⟨(d.equiv i : Fin n → ℝ), hBF (d.equiv i).2⟩) := rfl
          rw [h1, map_add, map_add]
        map_smul' := fun c w => by
          have h1 : (fun i => (c • w) ⟨(d.equiv i : Fin n → ℝ), hBF (d.equiv i).2⟩) =
              c • (fun i => w ⟨(d.equiv i : Fin n → ℝ), hBF (d.equiv i).2⟩) := rfl
          rw [h1, map_smul, map_smul]; rfl }
    let φ : (F → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w => p.2 ⬝ᵥ solLin w - w ⟨p.2, hf0F⟩
        map_add' := fun w₁ w₂ => by simp only [map_add, dotProduct_add, Pi.add_apply]; ring
        map_smul' := fun c w => by
          simp only [map_smul, dotProduct_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hφne : φ ≠ 0 := by
      intro h0
      let e0 : F → ℝ := Pi.single (⟨p.2, hf0F⟩ : F) (1 : ℝ)
      have hval := LinearMap.congr_fun h0 e0
      have hsol0 : solLin e0 = 0 := by
        have harg : (fun i => e0 ⟨(d.equiv i : Fin n → ℝ), hBF (d.equiv i).2⟩) = 0 := by
          ext i
          have hne : (⟨(d.equiv i : Fin n → ℝ), hBF (d.equiv i).2⟩ : F) ≠ ⟨p.2, hf0F⟩ := by
            intro h
            have hval : (d.equiv i : Fin n → ℝ) = p.2 := congrArg Subtype.val h
            exact hf0NotB (hval ▸ (d.equiv i).2)
          simp [e0, Pi.single_eq_of_ne hne]
        show d.frame.embed (d.evalEquiv.symm _) = 0
        rw [harg, map_zero, map_zero]
      have h1 : φ e0 = -1 := by
        show p.2 ⬝ᵥ solLin e0 - e0 ⟨p.2, hf0F⟩ = -1
        rw [hsol0, dotProduct_zero]
        have he0 : e0 ⟨p.2, hf0F⟩ = 1 :=
          Pi.single_eq_same (M := fun _ : F => ℝ) (⟨p.2, hf0F⟩ : F) (1 : ℝ)
        rw [he0]
        norm_num
      rw [h1, LinearMap.zero_apply] at hval
      norm_num at hval
    have hsetEq : badOpen p = {w : F → ℝ | φ w ≠ b₀ p.2 - p.2 ⬝ᵥ d.sol b₀} := by
      ext w
      have hsol_split : (topBasisOf p.1).sol (fun g => if hg : g ∈ F then b₀ g + w ⟨g, hg⟩ else 0) =
          d.sol b₀ + solLin w := by
        show d.sol (fun g => if hg : g ∈ F then b₀ g + w ⟨g, hg⟩ else 0) = d.sol b₀ + solLin w
        rw [SubspaceBasis.sol, SubspaceBasis.sol]
        have harg : (fun i => (fun g => if hg : g ∈ F then b₀ g + w ⟨g, hg⟩ else 0)
              (d.equiv i : Fin n → ℝ)) =
            (fun i => b₀ (d.equiv i : Fin n → ℝ)) +
              (fun i => w ⟨(d.equiv i : Fin n → ℝ), hBF (d.equiv i).2⟩) := by
          ext i
          simp only [hBF (d.equiv i).2, dite_true, Pi.add_apply]
        rw [harg, map_add, map_add]
        rfl
      simp only [badOpen, Set.mem_ofPred_eq, hf0F, dite_true, hsol_split, dotProduct_add]
      show p.2 ⬝ᵥ d.sol b₀ + p.2 ⬝ᵥ solLin w ≠ b₀ p.2 + w ⟨p.2, hf0F⟩ ↔
        p.2 ⬝ᵥ solLin w - w ⟨p.2, hf0F⟩ ≠ b₀ p.2 - p.2 ⬝ᵥ d.sol b₀
      constructor <;> intro h h' <;> apply h <;> linarith
    rw [hsetEq]
    exact isOpen_and_dense_linear_ne φ hφne _
  obtain ⟨_, hdBad⟩ := isOpen_and_dense_finset_biInter BadPairs badOpen hbadOpen
  let box : Set (F → ℝ) := {w : F → ℝ | ∀ f : F, |w f| < ε}
  have hbox_open : IsOpen box := by
    have heq : box = ⋂ f : F, {w : F → ℝ | |w f| < ε} := by ext w; simp [box]
    rw [heq]
    exact isOpen_iInter_of_finite fun f =>
      isOpen_lt (continuous_abs.comp (continuous_apply f)) continuous_const
  have hbox_ne : box.Nonempty := ⟨0, fun _ => by simpa using hεpos⟩
  obtain ⟨w_gen, hw_box, hw_bad⟩ := hdBad.inter_open_nonempty box hbox_open hbox_ne
  let v : (Fin n → ℝ) → ℝ := fun g => if hg : g ∈ F then w_gen ⟨g, hg⟩ else 0
  have hv_lt : ∀ f ∈ F, |v f| < ε := fun f hf => by
    dsimp only [v]; simp only [hf, dite_true]; exact hw_box ⟨f, hf⟩
  have hv_gen : ∀ (B : ℬ_top) (f₀ : Fin n → ℝ), f₀ ∈ F \ B.1 →
      f₀ ⬝ᵥ (topBasisOf B).sol (fun g => b₀ g + v g) ≠ b₀ f₀ + v f₀ := by
    intro B f₀ hf₀
    have hp : (⟨B, f₀⟩ : Σ B : ℬ_top, (Fin n → ℝ)) ∈ BadPairs :=
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hf₀⟩
    have h1 : w_gen ∈ badOpen ⟨B, f₀⟩ := Set.mem_iInter₂.mp hw_bad ⟨B, f₀⟩ hp
    have hf₀F : f₀ ∈ F := (Finset.mem_sdiff.mp hf₀).1
    have hfun : (fun g => if hg : g ∈ F then b₀ g + w_gen ⟨g, hg⟩ else 0) =
        fun g => if g ∈ F then b₀ g + v g else 0 := by
      ext g; split_ifs with hg <;> simp [v, hg]
    have hsol_eq : (topBasisOf B).sol (fun g => if hg : g ∈ F then b₀ g + w_gen ⟨g, hg⟩ else 0) =
        (topBasisOf B).sol (fun g => b₀ g + v g) := by
      have hBF : B.1 ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp B.2).1
      rw [SubspaceBasis.sol, SubspaceBasis.sol]
      congr 2; ext i; simp [v, hBF (topBasisOf B |>.equiv i).2]
    dsimp only [badOpen, Set.mem_ofPred_eq] at h1
    rw [hsol_eq] at h1
    simpa [v, hf₀F] using h1
  -- Define `S = {x | ∀ f ∈ F, f ⬝ᵥ x ≤ b₀ f + v f}`.
  set b : (Fin n → ℝ) → ℝ := fun g => b₀ g + v g with hb_def
  set S : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ f ∈ F, f ⬝ᵥ x ≤ b f} with hS_def
  -- (1) `(1/2) K ⊆ S ⊆ 2 K`, hence `S` is compact, convex, `0 ∈ interior S`, and a polytope!
  have hS_sup : ((1 / 2 : ℝ) • K) ⊆ S := by
    rintro _ ⟨x, hxK, rfl⟩ f hfF
    have h1 := abs_lt.mp ((hv_lt f hfF).trans_le (min_le_left _ _) |>.trans (hε₁lt f hfF))
    have hx : f ⬝ᵥ x ≤ b₀ f := le_support hK.isConvexBody.2.1 hxK
    rw [dotProduct_smul, smul_eq_mul]
    have hpos := hb₀_pos f hfF
    dsimp only [b]; nlinarith
  have hS_sub : S ⊆ ((2 : ℝ) • K) := by
    intro x hxS
    refine ⟨(1 / 2 : ℝ) • x, ?_, by
      show (2 : ℝ) • ((1 / 2 : ℝ) • x) = x; rw [smul_smul]; norm_num⟩
    rw [hKeq]
    intro f hfF
    have h1 := abs_lt.mp ((hv_lt f hfF).trans_le (min_le_left _ _) |>.trans (hε₁lt f hfF))
    have hx := hxS f hfF
    rw [dotProduct_smul, smul_eq_mul]
    have hpos := hb₀_pos f hfF
    dsimp only [b] at hx; nlinarith
  have hSclosed : IsClosed S := by
    have heq : S = ⋂ f ∈ F, {x : Fin n → ℝ | f ⬝ᵥ x ≤ b f} := by ext x; simp [S]
    rw [heq]
    refine isClosed_biInter fun f _ => ?_
    have hc : Continuous fun x : Fin n → ℝ => f ⬝ᵥ x := by simp only [dotProduct]; fun_prop
    exact isClosed_le hc continuous_const
  have hScpt : IsCompact S := (hK.isConvexBody.2.1.smul (2 : ℝ)).of_isClosed_subset hSclosed hS_sub
  have hScvx : Convex ℝ S := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hc12 f hfF
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx f hfF) hc₁
    have h2 := mul_le_mul_of_nonneg_left (hy f hfF) hc₂
    calc c₁ * (f ⬝ᵥ x) + c₂ * (f ⬝ᵥ y) ≤ c₁ * b f + c₂ * b f := add_le_add h1 h2
      _ = (c₁ + c₂) * b f := by ring
      _ = b f := by rw [hc12, one_mul]
  have hS0 : (0 : Fin n → ℝ) ∈ interior S := by
    have h0half : (0 : Fin n → ℝ) ∈ interior ((1 / 2 : ℝ) • K) := by
      let h : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)
      have himg : h '' K = (1 / 2 : ℝ) • K := rfl
      rw [← himg, ← h.image_interior]
      exact ⟨0, h0, by simp [h]⟩
    exact interior_mono hS_sup h0half
  -- Every extreme point of `S` equals `(topBasisOf B).sol b` for some `B ∈ ℬ_top`.
  have hS_ext : ∀ x ∈ S.extremePoints ℝ, ∃ B : ℬ_top, x = (topBasisOf B).sol b := by
    intro x hx
    have hSeq' : S = {z : Fin n → ℝ | z - 0 ∈ (⊤ : Submodule ℝ (Fin n → ℝ)) ∧
        ∀ f ∈ F, f ⬝ᵥ z ≤ b f} := by ext z; simp [S]
    have hspan := span_active_eq_of_mem_extremePoints (W := ⊤) (fun _ _ => Submodule.mem_top)
      b 0 (hSeq' ▸ hx)
    obtain ⟨B₀, hB₀sub, hB₀card, hB₀li⟩ :=
      exists_subset_basis_in_submodule (W := ⊤) (fun _ _ => Submodule.mem_top) hspan
    have hB₀F : B₀ ⊆ F := hB₀sub.trans (Finset.filter_subset _ F)
    have hB₀card' : B₀.card = n := by rwa [finrank_top, finrank_fin_fun] at hB₀card
    have hB₀mem : B₀ ∈ ℬ_top := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB₀F, hB₀card', hB₀li⟩
    refine ⟨⟨B₀, hB₀mem⟩, (topBasisOf ⟨B₀, hB₀mem⟩).eq_sol_of_forall_dot b Submodule.mem_top
      fun f hf => (Finset.mem_filter.mp (hB₀sub hf)).2⟩
  have hS_ext_fin : (S.extremePoints ℝ).Finite := by
    refine ((Finset.univ : Finset ℬ_top).image (fun B => (topBasisOf B).sol b)).finite_toSet.subset ?_
    intro x hx
    obtain ⟨B, rfl⟩ := hS_ext x hx
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ B))
  have hS_ext_ne : (S.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcl := closure_convexHull_extremePoints hScpt hScvx
    rw [hemp, convexHull_empty, closure_empty] at hcl
    have h0S : (0 : Fin n → ℝ) ∈ S := interior_subset hS0
    rw [← hcl] at h0S
    exact h0S
  have hSpoly : IsPolytope S := by
    refine ⟨S.extremePoints ℝ, hS_ext_fin, hS_ext_ne, ?_⟩
    have hcl := closure_convexHull_extremePoints hScpt hScvx
    rw [(hS_ext_fin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at hcl
    exact hcl.symm
  have hSfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin n → ℝ)) n S := by
    refine ⟨hSpoly, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hSpoly.isConvexBody.2.2
      hSpoly.isConvexBody.1).mp ⟨0, hS0⟩
  -- (2) `IsSimpleIn ⊤ n S`.
  have hSsimple : IsSimpleIn (⊤ : Submodule ℝ (Fin n → ℝ)) n S := by
    intro x hx
    have hge : n ≤ (activeFacets (⊤ : Submodule ℝ (Fin n → ℝ)) n S x).card :=
      le_card_activeFacets_of_mem_extremePoints hSfull hn hx
    obtain ⟨B, rfl⟩ := hS_ext x hx
    have hsub : activeFacets (⊤ : Submodule ℝ (Fin n → ℝ)) n S ((topBasisOf B).sol b) ⊆ B.1 := by
      intro f hf
      have hfFN : f ∈ facetNormals (⊤ : Submodule ℝ (Fin n → ℝ)) n S := (Finset.mem_filter.mp hf).1
      have hxf : (topBasisOf B).sol b ∈ normalFace S f := (Finset.mem_filter.mp hf).2
      obtain ⟨hfF, hsupp_f⟩ := facetNormals_subset_of_hrep hn hFunit b hS_def hSpoly hS0 hfFN
      by_contra hfNotB
      have hne := hv_gen B f (Finset.mem_sdiff.mpr ⟨hfF, hfNotB⟩)
      have heq : f ⬝ᵥ (topBasisOf B).sol b = b f := by
        rw [support_eq_of_mem_normalFace hxf, hsupp_f]
      exact hne heq
    have hle : (activeFacets (⊤ : Submodule ℝ (Fin n → ℝ)) n S ((topBasisOf B).sol b)).card ≤ n :=
      (Finset.card_le_card hsub).trans_eq (Finset.mem_filter.mp B.2).2.1
    exact le_antisymm hle hge
  -- (3) Refinement property: `∀ u, vectorSpan ℝ (normalFace K u) ≤ vectorSpan ℝ (normalFace S u)`.
  have hrefine : ∀ u : Fin n → ℝ, vectorSpan ℝ (normalFace K u) ≤ vectorSpan ℝ (normalFace S u) := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0
      rw [normalFace_zero, normalFace_zero, hKfull.2.1, hSfull.2.1]
    · -- Locate `E = normalFace K u` in `Faces`.
      have hEconv : normalFace K u = convexHull ℝ (normalFace Agen u) := by
        rw [hKgen]; exact normalFace_convexHull hAfin u
      have hBfin : (normalFace Agen u).Finite := hAfin.subset (normalFace_subset Agen u)
      set A0 : Finset (Fin n → ℝ) := hBfin.toFinset
      have hA0sub : A0 ⊆ Afin := fun x hx =>
        hAfin.mem_toFinset.mpr ((normalFace_subset Agen u) (hBfin.mem_toFinset.mp hx))
      have hA0coe : (A0 : Set (Fin n → ℝ)) = normalFace Agen u := hBfin.coe_toFinset
      have hA0mem : A0 ∈ Faces := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hA0sub, u, hu0, by rw [hA0coe]; exact hEconv⟩
      set A' : Faces := ⟨A0, hA0mem⟩
      have hEeq : normalFace K u = faceOf A' := by rw [hEconv, ← hA0coe]
      set V := vspanOf A'
      set Wperp := orthOf A'
      set A_E := facetsOf A'
      have hu_orth : u ∈ Wperp := fun w hw =>
        dotProduct_eq_zero_of_mem_vectorSpan (fun y hy =>
          support_eq_of_mem_normalFace (hEeq.symm ▸ hy)) w hw
      have hup_pos : 0 < u ⬝ᵥ pOFace A' := by
        have h1 : u ⬝ᵥ pFace A' = support K u :=
          support_eq_of_mem_normalFace (hEeq.symm ▸ hpFace_mem A')
        have h2 : u ⬝ᵥ pVFace A' = 0 := hu_orth _ (hpVFace_mem A')
        rw [hpFace_eq A', dotProduct_add, h2, zero_add] at h1
        rw [h1]
        exact support_pos_of_mem_interior hK.isConvexBody.2.1 hK.isConvexBody.1 h0 hu0
      -- Define `C_v = {y ∈ Wperp | ∀ f ∈ A_E, f ⬝ᵥ y ≤ b f}` and `C_v⁺ = {y ∈ C_v | 0 ≤ u ⬝ᵥ y}`.
      let Cv : Set (Fin n → ℝ) := {y : Fin n → ℝ | y ∈ Wperp ∧ ∀ f ∈ A_E, f ⬝ᵥ y ≤ b f}
      let CvPos : Set (Fin n → ℝ) := {y : Fin n → ℝ | y ∈ Cv ∧ 0 ≤ u ⬝ᵥ y}
      have hhalf_mem : (1 / 2 : ℝ) • pOFace A' ∈ CvPos := by
        refine ⟨⟨Wperp.smul_mem _ (hpOFace_mem A'), fun f hfA => ?_⟩, ?_⟩
        · have hfF : f ∈ F := (Finset.mem_filter.mp hfA).1
          have hsub : faceOf A' ⊆ normalFace K f := (Finset.mem_filter.mp hfA).2
          have hfp : f ⬝ᵥ pFace A' = b₀ f := support_eq_of_mem_normalFace (hsub (hpFace_mem A'))
          have hfv : f ⬝ᵥ pVFace A' = 0 :=
            (hspan_face A' ▸ Submodule.subset_span hfA) _ (hpVFace_mem A')
          rw [hpFace_eq A', dotProduct_add, hfv, zero_add] at hfp
          have h1 := abs_lt.mp ((hv_lt f hfF).trans_le (min_le_left _ _) |>.trans (hε₁lt f hfF))
          rw [dotProduct_smul, smul_eq_mul, hfp]
          have hpos := hb₀_pos f hfF
          dsimp only [b]; nlinarith
        · rw [dotProduct_smul, smul_eq_mul]; positivity
      -- Show `CvPos` is compact via compactness of the unit sphere `Σ ⊂ Wperp`!
      have hW_pos : 0 < Module.finrank ℝ Wperp := by
        by_contra h0dim
        have hbot : Wperp = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have hu_bot : u = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ hu_orth)
        exact hu0 hu_bot
      let unitSph : Set (Fin n → ℝ) := {z : Fin n → ℝ | z ∈ Wperp ∧ z ⬝ᵥ z = 1}
      have hSphCpt : IsCompact unitSph := by
        obtain ⟨fr⟩ := exists_orthonormalFrame Wperp rfl
        have h1 : unitSph = fr.embed '' {z : Fin (Module.finrank ℝ Wperp) → ℝ | z ⬝ᵥ z = 1} := by
          ext x
          simp only [unitSph, Set.mem_ofPred_eq, Set.mem_image]
          constructor
          · rintro ⟨hxW, hx1⟩
            refine ⟨fr.coord x, ?_, fr.embed_coord hxW⟩
            rw [← fr.dot_embed, fr.embed_coord hxW]; exact hx1
          · rintro ⟨z, hz1, rfl⟩
            exact ⟨fr.embed_mem z, by rw [fr.dot_embed]; exact hz1⟩
        rw [h1]
        refine IsCompact.image ?_ fr.embed.continuous_of_finiteDimensional
        have hclosed : IsClosed {z : Fin (Module.finrank ℝ Wperp) → ℝ | z ⬝ᵥ z = 1} := by
          have hc : Continuous fun z : Fin (Module.finrank ℝ Wperp) → ℝ => z ⬝ᵥ z := by
            simp only [dotProduct]; fun_prop
          exact isClosed_eq hc continuous_const
        have hsub : {z : Fin (Module.finrank ℝ Wperp) → ℝ | z ⬝ᵥ z = 1} ⊆
            Metric.closedBall (0 : Fin (Module.finrank ℝ Wperp) → ℝ) 1 := by
          intro z hz
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          intro i
          rw [Real.norm_eq_abs]
          have hle : z i * z i ≤ z ⬝ᵥ z :=
            Finset.single_le_sum (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i)
          rw [hz] at hle
          nlinarith [sq_abs (z i)]
        exact (isCompact_closedBall 0 1).of_isClosed_subset hclosed hsub
      have hSphNe : unitSph.Nonempty := by
        have hrr : 0 < u ⬝ᵥ u := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
          exact Finset.sum_pos' (fun j _ => mul_self_nonneg (u j))
            ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
        set r := Real.sqrt (u ⬝ᵥ u)
        have hrpos : 0 < r := Real.sqrt_pos.mpr hrr
        refine ⟨r⁻¹ • u, Wperp.smul_mem _ hu_orth, ?_⟩
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hsq : r ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hrr.le
        field_simp [hrpos.ne']; linarith
      let Φ : (Fin n → ℝ) → ℝ := fun z => max (-(u ⬝ᵥ z)) (∑ f ∈ A_E, max (f ⬝ᵥ z) 0)
      have hΦcont : Continuous Φ := by
        have h1 : Continuous fun z : Fin n → ℝ => -(u ⬝ᵥ z) := by simp only [dotProduct]; fun_prop
        have h2 : Continuous fun z : Fin n → ℝ => ∑ f ∈ A_E, max (f ⬝ᵥ z) 0 := by
          refine continuous_finsetSum _ fun f _ => ?_
          have hf : Continuous fun z : Fin n → ℝ => f ⬝ᵥ z := by simp only [dotProduct]; fun_prop
          exact hf.max continuous_const
        exact h1.max h2
      have hΦpos : ∀ z ∈ unitSph, 0 < Φ z := by
        intro z ⟨hzW, hz1⟩
        by_cases hall : ∀ f ∈ A_E, f ⬝ᵥ z ≤ 0
        · -- Show `u ⬝ᵥ z < 0`: for tiny `s > 0`, `pFace A' + s • z ∈ K`!
          have hzne : z ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hz1; norm_num at hz1
          have hgap : ∀ f ∈ F \ A_E, 0 < (b₀ f - f ⬝ᵥ pFace A') / (|f ⬝ᵥ z| + 1) :=
            fun f hf => div_pos (sub_pos.mpr (hpFace_slack A' f hf)) (by positivity)
          obtain ⟨s, hspos, hslt⟩ := exists_pos_lt_finset (F \ A_E) _ hgap
          have hpzK : pFace A' + s • z ∈ K := by
            rw [hKeq]
            intro f hfF
            by_cases hfA : f ∈ A_E
            · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
              have hle1 : f ⬝ᵥ pFace A' ≤ b₀ f :=
                le_support hK.isConvexBody.2.1 ((normalFace_subset K u) (hEeq.symm ▸ hpFace_mem A'))
              have hle2 : s * (f ⬝ᵥ z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hspos.le (hall f hfA)
              linarith
            · have hfFA : f ∈ F \ A_E := Finset.mem_sdiff.mpr ⟨hfF, hfA⟩
              have hlt := hslt f hfFA
              rw [lt_div_iff₀ (by positivity)] at hlt
              rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
              have hle : s * (f ⬝ᵥ z) ≤ s * (|f ⬝ᵥ z| + 1) := by
                nlinarith [le_abs_self (f ⬝ᵥ z), abs_nonneg (f ⬝ᵥ z)]
              linarith
          have huz_le : u ⬝ᵥ z ≤ 0 := by
            have h1 := (hEeq.symm ▸ hpFace_mem A').2 _ hpzK
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
            nlinarith
          have huz_lt : u ⬝ᵥ z < 0 := by
            refine lt_of_le_of_ne huz_le fun huz0 => hzne ?_
            have hpzE : pFace A' + s • z ∈ faceOf A' := by
              rw [← hEeq]
              refine ⟨hpzK, fun y hyK => ?_⟩
              rw [dotProduct_add, dotProduct_smul, smul_eq_mul, huz0, mul_zero, add_zero]
              exact (hEeq.symm ▸ hpFace_mem A').2 y hyK
            have hszV : s • z ∈ V := by
              have h := vsub_mem_vectorSpan ℝ hpzE (hpFace_mem A')
              simpa [vsub_eq_sub] using h
            have hzV : z ∈ V := by
              have h := Submodule.smul_mem _ s⁻¹ hszV
              rwa [smul_smul, inv_mul_cancel₀ hspos.ne', one_smul] at h
            have hzz0 : z ⬝ᵥ z = 0 := hzW z hzV
            linarith
          exact lt_max_of_lt_left (neg_pos.mpr huz_lt)
        · push Not at hall
          obtain ⟨f, hfA, hfzpos⟩ := hall
          refine lt_max_of_lt_right ?_
          exact lt_of_lt_of_le (lt_max_of_lt_left hfzpos)
            (Finset.single_le_sum (fun g _ => le_max_right (g ⬝ᵥ z) 0) hfA)
      obtain ⟨z_min, hz_min_mem, hz_min⟩ := hSphCpt.exists_isMinOn hSphNe hΦcont.continuousOn
      set η := Φ z_min
      have hηpos : 0 < η := hΦpos z_min hz_min_mem
      set Bsum := ∑ f ∈ A_E, max (b f) 0
      have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun f _ => le_max_right _ _
      set R := Bsum / η + 1
      have hRpos : 0 < R := by positivity
      have hCvPos_sub : CvPos ⊆ Metric.closedBall (0 : Fin n → ℝ) R := by
        intro y ⟨⟨hyW, hyA⟩, hyu⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        by_cases hy0 : y = 0
        · subst hy0; simpa using hRpos.le
        · have hyy : 0 < y ⬝ᵥ y := by
            obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
            exact Finset.sum_pos' (fun j _ => mul_self_nonneg (y j))
              ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
          set r := Real.sqrt (y ⬝ᵥ y)
          have hrpos : 0 < r := Real.sqrt_pos.mpr hyy
          have hz_mem : r⁻¹ • y ∈ unitSph := by
            refine ⟨Wperp.smul_mem _ hyW, ?_⟩
            rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            have hsq : r ^ 2 = y ⬝ᵥ y := Real.sq_sqrt hyy.le
            field_simp [hrpos.ne']; linarith
          have hηle : η ≤ Φ (r⁻¹ • y) := hz_min hz_mem
          have hneg_le : -(u ⬝ᵥ (r⁻¹ • y)) ≤ 0 := by
            rw [dotProduct_smul, smul_eq_mul]
            nlinarith [inv_pos.mpr hrpos]
          have hsum_le : ∑ f ∈ A_E, max (f ⬝ᵥ (r⁻¹ • y)) 0 ≤ r⁻¹ * Bsum := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun f hfA => ?_
            rw [dotProduct_smul, smul_eq_mul]
            exact max_le
              (mul_le_mul_of_nonneg_left ((hyA f hfA).trans (le_max_left _ _))
                (inv_pos.mpr hrpos).le)
              (mul_nonneg (inv_pos.mpr hrpos).le (le_max_right _ _))
          have hΦle : Φ (r⁻¹ • y) ≤ r⁻¹ * Bsum := max_le (hneg_le.trans (by positivity)) hsum_le
          have hrle : r ≤ Bsum / η := by
            have h1 : η ≤ r⁻¹ * Bsum := hηle.trans hΦle
            rw [le_div_iff₀ hηpos]
            have h2 := mul_le_mul_of_nonneg_left h1 hrpos.le
            rw [← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul] at h2
            linarith
          rw [pi_norm_le_iff_of_nonneg hRpos.le]
          intro i
          rw [Real.norm_eq_abs]
          have hle_y : |y i| ≤ r := by
            have h1 : y i * y i ≤ y ⬝ᵥ y :=
              Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
            have h2 : r ^ 2 = y ⬝ᵥ y := Real.sq_sqrt hyy.le
            nlinarith [sq_abs (y i), abs_nonneg (y i)]
          linarith
      have hCvPos_closed : IsClosed CvPos := by
        have hWclosed : IsClosed (Wperp : Set (Fin n → ℝ)) := Wperp.closed_of_finiteDimensional
        have hAclosed : IsClosed (⋂ f ∈ A_E, {y : Fin n → ℝ | f ⬝ᵥ y ≤ b f}) :=
          isClosed_biInter fun f _ => by
            have hc : Continuous fun y : Fin n → ℝ => f ⬝ᵥ y := by simp only [dotProduct]; fun_prop
            exact isClosed_le hc continuous_const
        have huclosed : IsClosed {y : Fin n → ℝ | 0 ≤ u ⬝ᵥ y} := by
          have hc : Continuous fun y : Fin n → ℝ => u ⬝ᵥ y := by simp only [dotProduct]; fun_prop
          exact isClosed_le continuous_const hc
        have heq : CvPos = ((Wperp : Set (Fin n → ℝ)) ∩ ⋂ f ∈ A_E, {y | f ⬝ᵥ y ≤ b f}) ∩
            {y | 0 ≤ u ⬝ᵥ y} := by
          ext y; simp [CvPos, Cv]
        rw [heq]
        exact (hWclosed.inter hAclosed).inter huclosed
      have hCvPos_cpt : IsCompact CvPos :=
        (isCompact_closedBall 0 R).of_isClosed_subset hCvPos_closed hCvPos_sub
      have hCvPos_cvx : Convex ℝ CvPos := by
        intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc12
        refine ⟨⟨Wperp.add_mem (Wperp.smul_mem _ hy₁.1.1) (Wperp.smul_mem _ hy₂.1.1), fun f hfA => ?_⟩, ?_⟩
        · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have h1 := mul_le_mul_of_nonneg_left (hy₁.1.2 f hfA) hc₁
          have h2 := mul_le_mul_of_nonneg_left (hy₂.1.2 f hfA) hc₂
          calc c₁ * (f ⬝ᵥ y₁) + c₂ * (f ⬝ᵥ y₂) ≤ c₁ * b f + c₂ * b f := add_le_add h1 h2
            _ = (c₁ + c₂) * b f := by ring
            _ = b f := by rw [hc12, one_mul]
        · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          nlinarith [hy₁.2, hy₂.2]
      -- Maximize `u` on `CvPos` and extract an extreme point `y_v` of `normalFace CvPos u`.
      have hM_cpt : IsCompact (normalFace CvPos u) := isCompact_normalFace hCvPos_cpt u
      have hM_ne : (normalFace CvPos u).Nonempty :=
        normalFace_nonempty hCvPos_cpt ⟨_, hhalf_mem⟩ u
      have hM_cvx : Convex ℝ (normalFace CvPos u) := by
        intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc12
        refine ⟨hCvPos_cvx hy₁.1 hy₂.1 hc₁ hc₂ hc12, fun z hz => ?_⟩
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h1 := mul_le_mul_of_nonneg_left (hy₁.2 z hz) hc₁
        have h2 := mul_le_mul_of_nonneg_left (hy₂.2 z hz) hc₂
        calc u ⬝ᵥ z = (c₁ + c₂) * (u ⬝ᵥ z) := by rw [hc12, one_mul]
          _ = c₁ * (u ⬝ᵥ z) + c₂ * (u ⬝ᵥ z) := by ring
          _ ≤ c₁ * (u ⬝ᵥ y₁) + c₂ * (u ⬝ᵥ y₂) := add_le_add h1 h2
      have hM_ext_ne : ((normalFace CvPos u).extremePoints ℝ).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hcl := closure_convexHull_extremePoints hM_cpt hM_cvx
        rw [hemp, convexHull_empty, closure_empty] at hcl
        obtain ⟨z, hz⟩ := hM_ne
        rw [← hcl] at hz
        exact hz
      obtain ⟨yv, hyvM⟩ := hM_ext_ne
      have hyv_pos : 0 < u ⬝ᵥ yv := by
        have h1 := hyvM.1.2 _ hhalf_mem
        rw [dotProduct_smul, smul_eq_mul] at h1
        linarith
      -- Since `u ⬝ᵥ yv > 0`, `yv` is an extreme point of `Cv` (the `u ⬝ᵥ y ≥ 0` cut is inactive)!
      have hyv_Cv_ext : yv ∈ Cv.extremePoints ℝ := by
        have hyv_pos_ext : yv ∈ CvPos.extremePoints ℝ := extremePoints_normalFace_subset u hyvM
        refine ⟨hyv_pos_ext.1.1, fun y₁ hy₁ y₂ hy₂ hmem => ?_⟩
        obtain ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ := hmem
        -- Shrink `y₁, y₂` slightly toward `yv` so both have `u ⬝ᵥ ≥ 0`.
        set M_abs : ℝ := max |u ⬝ᵥ (y₁ - yv)| |u ⬝ᵥ (y₂ - yv)|
        set α : ℝ := min 1 ((u ⬝ᵥ yv) / (2 * (M_abs + 1)))
        have hM_nn : 0 ≤ M_abs := le_max_of_le_left (abs_nonneg _)
        have hαpos : 0 < α := lt_min zero_lt_one (div_pos hyv_pos (by positivity))
        have hαle1 : α ≤ 1 := min_le_left _ _
        set z₁ := (1 - α) • yv + α • y₁
        set z₂ := (1 - α) • yv + α • y₂
        have hCv_cvx : Convex ℝ Cv := fun a ha b' hb' t₁ t₂ ht₁ ht₂ ht12 =>
          ⟨Wperp.add_mem (Wperp.smul_mem _ ha.1) (Wperp.smul_mem _ hb'.1), fun f hfA => by
            rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            have h1 := mul_le_mul_of_nonneg_left (ha.2 f hfA) ht₁
            have h2 := mul_le_mul_of_nonneg_left (hb'.2 f hfA) ht₂
            calc t₁ * (f ⬝ᵥ a) + t₂ * (f ⬝ᵥ b') ≤ t₁ * b f + t₂ * b f := add_le_add h1 h2
              _ = (t₁ + t₂) * b f := by ring
              _ = b f := by rw [ht12, one_mul]⟩
        have hz₁ : z₁ ∈ CvPos := by
          refine ⟨hCv_cvx hyv_pos_ext.1.1 hy₁ (by linarith) hαpos.le (by ring), ?_⟩
          have heq : z₁ = yv + α • (y₁ - yv) := by
            ext i; simp only [z₁, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
          rw [heq, dotProduct_add, dotProduct_smul, smul_eq_mul]
          have hle1 : α ≤ (u ⬝ᵥ yv) / (2 * (M_abs + 1)) := min_le_right _ _
          rw [le_div_iff₀ (by positivity)] at hle1
          have hle2 : |u ⬝ᵥ (y₁ - yv)| ≤ M_abs := le_max_left _ _
          nlinarith [neg_abs_le (u ⬝ᵥ (y₁ - yv))]
        have hz₂ : z₂ ∈ CvPos := by
          refine ⟨hCv_cvx hyv_pos_ext.1.1 hy₂ (by linarith) hαpos.le (by ring), ?_⟩
          have heq : z₂ = yv + α • (y₂ - yv) := by
            ext i; simp only [z₂, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
          rw [heq, dotProduct_add, dotProduct_smul, smul_eq_mul]
          have hle1 : α ≤ (u ⬝ᵥ yv) / (2 * (M_abs + 1)) := min_le_right _ _
          rw [le_div_iff₀ (by positivity)] at hle1
          have hle2 : |u ⬝ᵥ (y₂ - yv)| ≤ M_abs := le_max_right _ _
          nlinarith [neg_abs_le (u ⬝ᵥ (y₂ - yv))]
        have hmid : yv ∈ openSegment ℝ z₁ z₂ := by
          refine ⟨c₁, c₂, hc₁, hc₂, hc12, ?_⟩
          ext i
          have hc_i := congrFun hcomb i
          simp only [z₁, z₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc_i ⊢
          linear_combination α * hc_i + (1 - α) * yv i * hc12
        have hz1eq : z₁ = yv := hyv_pos_ext.2 hz₁ hz₂ hmid
        ext i
        have hi := congrFun hz1eq i
        simp only [z₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        nlinarith
      -- Express `yv = (subBasisOf A' B).sol b` for some basis `B ∈ basesOf A'`.
      have hCv_eq : Cv = {y : Fin n → ℝ | y - 0 ∈ Wperp ∧ ∀ f ∈ A_E, f ⬝ᵥ y ≤ b f} := by
        ext y; simp [Cv]
      have hA_E_sub : ∀ f ∈ A_E, f ∈ Wperp := fun f hf => by
        change f ∈ orthOf A'
        rw [← hspan_face A']
        exact Submodule.subset_span hf
      have hspan_yv := span_active_eq_of_mem_extremePoints hA_E_sub b 0 (hCv_eq ▸ hyv_Cv_ext)
      obtain ⟨B₀, hB₀sub, hB₀card, hB₀li⟩ := exists_subset_basis_in_submodule
        (fun f hf => hA_E_sub f (Finset.mem_filter.mp hf).1) hspan_yv
      have hB₀A : B₀ ⊆ A_E := hB₀sub.trans (Finset.filter_subset _ A_E)
      have hB₀mem : B₀ ∈ basesOf A' :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB₀A, hB₀card, hB₀li⟩
      set B : basesOf A' := ⟨B₀, hB₀mem⟩
      have hyv_eq : yv = (subBasisOf A' B).sol b :=
        (subBasisOf A' B).eq_sol_of_forall_dot b hyv_Cv_ext.1.1
          fun f hf => (Finset.mem_filter.mp (hB₀sub hf)).2
      -- Define `x* := pVFace A' + yv` and check strict slack on `F \ A_E`!
      set xstar := pVFace A' + yv
      have hxstar_slack : ∀ f ∈ F \ A_E, f ⬝ᵥ xstar < b f := by
        intro f hfFA
        have hfF : f ∈ F := (Finset.mem_sdiff.mp hfFA).1
        have htr : (⟨A', (B, f)⟩ : Σ A' : Faces, basesOf A' × (Fin n → ℝ)) ∈ Triples :=
          Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, hfFA⟩⟩
        have hεlt : ε < margin ⟨A', (B, f)⟩ :=
          lt_of_le_of_lt (min_le_right _ _) (hε₂lt _ htr)
        dsimp only [margin] at hεlt
        rw [lt_div_iff₀ (by linarith [(subBasisOf A' B).lipConst_nonneg f])] at hεlt
        have hbound : ∀ g ∈ B.1, |b g - b₀ g| ≤ ε := fun g hg => by
          have hgF : g ∈ F := (Finset.mem_filter.mp (hB₀A hg)).1
          have h1 : b g - b₀ g = v g := by simp [b]
          rw [h1]
          exact (hv_lt g hgF).le
        have hlip := (subBasisOf A' B).abs_dot_sol_sub_le b b₀ f hbound
        rw [← hyv_eq, hsol_b0 A' B] at hlip
        have hdecomp : xstar = pFace A' + (yv - pOFace A') := by
          dsimp only [xstar]; rw [hpFace_eq A']; abel
        rw [hdecomp, dotProduct_add]
        have hdot : f ⬝ᵥ (yv - pOFace A') ≤ (subBasisOf A' B).lipConst f * ε :=
          (le_abs_self _).trans hlip
        have hv_f : -(v f) ≤ ε := by linarith [(abs_lt.mp (hv_lt f hfF)).1]
        dsimp only [b]
        linarith
      -- Show `xstar + t • w ∈ normalFace S u` for every `w ∈ V` and tiny `t > 0`!
      have hmax_S : ∀ z ∈ S, u ⬝ᵥ z ≤ u ⬝ᵥ xstar := by
        intro z hzS
        obtain ⟨zV, zO, hzV, hzO, hzEq⟩ := decomp_orthSubspace V z
        have hzO_Cv : zO ∈ Cv := by
          refine ⟨hzO, fun f hfA => ?_⟩
          have hfF : f ∈ F := (Finset.mem_filter.mp hfA).1
          have hfzV : f ⬝ᵥ zV = 0 := (hspan_face A' ▸ Submodule.subset_span hfA) zV hzV
          have h1 := hzS f hfF
          rw [hzEq, dotProduct_add, hfzV, zero_add] at h1
          exact h1
        have huz : u ⬝ᵥ z = u ⬝ᵥ zO := by
          rw [hzEq, dotProduct_add, hu_orth zV hzV, zero_add]
        have hux : u ⬝ᵥ xstar = u ⬝ᵥ yv := by
          rw [dotProduct_add, hu_orth _ (hpVFace_mem A'), zero_add]
        rw [huz, hux]
        by_cases hnn : 0 ≤ u ⬝ᵥ zO
        · exact hyvM.1.2 zO ⟨hzO_Cv, hnn⟩
        · linarith
      rw [hEeq]
      intro w hwV
      have hgap : ∀ f ∈ F \ A_E, 0 < (b f - f ⬝ᵥ xstar) / (|f ⬝ᵥ w| + 1) :=
        fun f hf => div_pos (sub_pos.mpr (hxstar_slack f hf)) (by positivity)
      obtain ⟨t, htpos, htlt⟩ := exists_pos_lt_finset (F \ A_E) _ hgap
      have hxstar_S : xstar ∈ S := fun f hfF => by
        by_cases hfA : f ∈ A_E
        · rw [dotProduct_add, hA_E_sub f hfA _ (hpVFace_mem A'), zero_add]
          exact hyv_Cv_ext.1.2 f hfA
        · exact (hxstar_slack f (Finset.mem_sdiff.mpr ⟨hfF, hfA⟩)).le
      have hxstar_F : xstar ∈ normalFace S u := ⟨hxstar_S, hmax_S⟩
      have hplus_S : xstar + t • w ∈ S := fun f hfF => by
        by_cases hfA : f ∈ A_E
        · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hA_E_sub f hfA w hwV, mul_zero,
            add_zero]
          exact hxstar_S f hfF
        · have hfFA : f ∈ F \ A_E := Finset.mem_sdiff.mpr ⟨hfF, hfA⟩
          have hlt := htlt f hfFA
          rw [lt_div_iff₀ (by positivity)] at hlt
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          have hle : t * (f ⬝ᵥ w) ≤ t * (|f ⬝ᵥ w| + 1) := by
            nlinarith [le_abs_self (f ⬝ᵥ w), abs_nonneg (f ⬝ᵥ w)]
          linarith
      have hplus_F : xstar + t • w ∈ normalFace S u := by
        refine ⟨hplus_S, fun z hzS => ?_⟩
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hu_orth w hwV, mul_zero, add_zero]
        exact hmax_S z hzS
      have htw : t • w ∈ vectorSpan ℝ (normalFace S u) := by
        have h := vsub_mem_vectorSpan ℝ hplus_F hxstar_F
        simpa [vsub_eq_sub] using h
      have hw_mem := Submodule.smul_mem _ t⁻¹ htw
      rwa [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul] at hw_mem
  exact ⟨S, hSpoly, hS0, hSsimple, hrefine⟩

end SimpleRefinement

/-! ### Simultaneous Minkowski smoothing and discharge of Alexandrov–Fenchel -/

section PolytopeApproximation

/-- Multilinear expansion of `multiMixedVolume (fun k => A k + t • B k)` for `t ≥ 0`:
it is a polynomial in `t` with constant term `multiMixedVolume A`. -/
theorem multiMixedVolume_add_smul_poly {n : ℕ} (A B : Fin n → Set (Fin n → ℝ))
    (hA : ∀ k, IsPolytope (A k)) (hB : ∀ k, IsPolytope (B k)) {t : ℝ} (ht : 0 ≤ t) :
    multiMixedVolume (fun k => A k + t • B k) =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
        t ^ I.card * multiMixedVolume (fun k => if k ∈ I then B k else A k) := by
  have haux : ∀ (s : Finset (Fin n)) (C : Fin n → Set (Fin n → ℝ)),
      (∀ k, IsPolytope (C k)) →
      multiMixedVolume (fun k => if k ∈ s then C k + t • B k else C k) =
        ∑ I ∈ s.powerset,
          t ^ I.card * multiMixedVolume (fun k => if k ∈ I then B k else C k) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        intro C _
        simp
    | insert a s ha ih =>
        intro C hC
        have hn0 : 0 < n := Fin.pos a
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 a
        have hswap_expand : ∀ (P : Fin (m + 1) → Set (Fin (m + 1) → ℝ)),
            (∀ k, k ≠ a → IsPolytope (P k)) →
            multiMixedVolume (Function.update P a (C a + t • B a)) =
              multiMixedVolume (Function.update P a (C a)) +
                t * multiMixedVolume (Function.update P a (B a)) := by
          intro P hP
          let Q : Fin m → Set (Fin (m + 1) → ℝ) := fun j => P (σ j.succ)
          have hQ : ∀ j : Fin m, IsPolytope (Q j) := fun j => by
            apply hP (σ j.succ)
            intro h
            have h0 : σ j.succ = σ 0 := by simpa [σ] using h
            exact Fin.succ_ne_zero j (σ.injective h0)
          have hcons_eq : ∀ X : Set (Fin (m + 1) → ℝ),
              (Function.update P a X) ∘ σ = Fin.cons X Q := by
            intro X
            funext k
            refine Fin.cases ?_ (fun j => ?_) k
            · simp [Function.comp_apply, σ]
            · have hne : σ j.succ ≠ a := fun h =>
                Fin.succ_ne_zero j (σ.injective (by simpa [σ] using h))
              simp [Function.comp_apply, Function.update_of_ne hne, Q]
          rw [← multiMixedVolume_comp_equiv _ σ, hcons_eq,
            ← multiMixedVolume_comp_equiv (Function.update P a (C a)) σ, hcons_eq,
            ← multiMixedVolume_comp_equiv (Function.update P a (B a)) σ, hcons_eq]
          have h1 := multiMixedVolume_cons_smul_add_smul (hC a) (hB a) hQ zero_le_one ht
          simpa [one_smul, one_mul] using h1
        let P : Fin (m + 1) → Set (Fin (m + 1) → ℝ) :=
          fun k => if k ∈ s then C k + t • B k else C k
        have hP_poly : ∀ k, k ≠ a → IsPolytope (P k) := fun k _ => by
          dsimp only [P]; split_ifs
          · exact by simpa [one_smul] using (hC k).smul_add_smul (hB k) 1 t
          · exact hC k
        have hupd1 : (fun k => if k ∈ insert a s then C k + t • B k else C k) =
            Function.update P a (C a + t • B a) := by
          funext k
          by_cases hka : k = a
          · subst hka; simp
          · simp [P, hka]
        have hupdC : Function.update P a (C a) = P := by
          funext k
          by_cases hka : k = a
          · subst hka; simp [P, ha]
          · simp [hka]
        let C' : Fin (m + 1) → Set (Fin (m + 1) → ℝ) := Function.update C a (B a)
        have hC' : ∀ k, IsPolytope (C' k) := fun k => by
          by_cases hka : k = a
          · subst hka; simpa [C'] using hB k
          · simpa [C', Function.update_of_ne hka] using hC k
        have hupdB : Function.update P a (B a) =
            fun k => if k ∈ s then C' k + t • B k else C' k := by
          funext k
          by_cases hka : k = a
          · subst hka; simp [C', ha]
          · simp [P, C', Function.update_of_ne hka]
        rw [hupd1, hswap_expand P hP_poly, hupdC, hupdB, ih C hC, ih C' hC',
          Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image (fun I₁ hI₁ I₂ hI₂ heq => by
            have h1 : a ∉ I₁ := fun h => ha (Finset.mem_powerset.mp hI₁ h)
            have h2 : a ∉ I₂ := fun h => ha (Finset.mem_powerset.mp hI₂ h)
            have := congrArg (fun T => Finset.erase T a) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun I hI => ?_
          have haI : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
          rw [Finset.card_insert_of_notMem haI, pow_succ', mul_assoc]
          congr 2
          congr 1
          funext k
          by_cases hka : k = a
          · subst hka; simp [C', haI]
          · simp [C', hka]
        · rw [Finset.disjoint_left]
          intro I hI hI'
          obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hI'
          exact ha (Finset.mem_powerset.mp hI (Finset.mem_insert_self a J))
  simpa using haux Finset.univ A hA

/-- Right-continuity at `0` of `t ↦ mixedVolume (K + t • S) (L + t • S) j`. -/
theorem tendsto_mixedVolume_add_smul {n : ℕ} {K L S : Set (Fin n → ℝ)}
    (hK : IsPolytope K) (hL : IsPolytope L) (hS : IsPolytope S) {j : ℕ} (hj : j ≤ n) :
    Tendsto (fun t : ℝ => mixedVolume (K + t • S) (L + t • S) j)
      (nhdsWithin 0 (Ioi 0)) (nhds (mixedVolume K L j)) := by
  let A : Fin n → Set (Fin n → ℝ) := fun k => if k.1 < j then L else K
  let B : Fin n → Set (Fin n → ℝ) := fun _ => S
  have hA : ∀ k, IsPolytope (A k) := fun k => by dsimp only [A]; split_ifs <;> assumption
  have hB : ∀ k, IsPolytope (B k) := fun _ => hS
  let poly : ℝ → ℝ := fun t =>
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
      t ^ I.card * multiMixedVolume (fun k => if k ∈ I then B k else A k)
  have hpoly0 : poly 0 = mixedVolume K L j := by
    dsimp only [poly]
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp only [Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty, ite_false]
      exact multiMixedVolume_eq_mixedVolume hK hL hj
    · intro I _ hIne
      have hcard : I.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hIne)
      rw [zero_pow hcard, zero_mul]
    · intro hemp
      exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) hemp
  have hpoly_cont : Continuous poly := by
    dsimp only [poly]
    refine continuous_finsetSum _ fun I _ => (continuous_pow I.card).mul continuous_const
  have htend : Tendsto poly (nhdsWithin 0 (Ioi 0)) (nhds (mixedVolume K L j)) := by
    rw [← hpoly0]
    exact hpoly_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hKt : IsPolytope (K + t • S) := by simpa [one_smul] using hK.smul_add_smul hS 1 t
  have hLt : IsPolytope (L + t • S) := by simpa [one_smul] using hL.smul_add_smul hS 1 t
  rw [← multiMixedVolume_eq_mixedVolume hKt hLt hj]
  have hfun : (fun k : Fin n => if k.1 < j then L + t • S else K + t • S) =
      fun k : Fin n => A k + t • B k := by
    funext k; dsimp only [A, B]; split_ifs <;> rfl
  rw [hfun]
  exact (multiMixedVolume_add_smul_poly A B hA hB ht.le).symm

/-- **Alexandrov–Fenchel inequality for general strongly isomorphic centered polytopes**:
for any `n ≥ 2`, any strongly isomorphic polytopes `K, L ⊂ ℝⁿ` with `0 ∈ interior K` and
`0 ∈ interior L`, and any `1 ≤ i ≤ n - 1`,
`mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2`. -/
theorem mixedVolume_mul_le_sq_of_stronglyIsomorphic_centered {n : ℕ} (hn : 2 ≤ n)
    {K L : Set (Fin n → ℝ)} (hK : IsPolytope K) (hL : IsPolytope L)
    (hK0 : (0 : Fin n → ℝ) ∈ interior K) (hL0 : (0 : Fin n → ℝ) ∈ interior L)
    (hKL : StronglyIsomorphic K L) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ n) :
    mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2 := by
  -- Obtain a simple refinement `S` of `K`.
  obtain ⟨S, hSpoly, hS0, hSsimple, hSref⟩ := exists_simple_refinement (by omega) hK hK0
  have hKfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin n → ℝ)) n K := by
    refine ⟨hK, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hK.isConvexBody.2.2 hK.isConvexBody.1).mp ⟨0, hK0⟩
  have hLfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin n → ℝ)) n L := by
    refine ⟨hL, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hL.isConvexBody.2.2 hL.isConvexBody.1).mp ⟨0, hL0⟩
  have hSfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin n → ℝ)) n S := by
    refine ⟨hSpoly, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hSpoly.isConvexBody.2.2
      hSpoly.isConvexBody.1).mp ⟨0, hS0⟩
  -- For every `t > 0`, `K + t • S` and `L + t • S` are strongly isomorphic to `S` (which is simple),
  -- so `alexandrovFenchel_simple` yields the inequality for `(K + t • S, L + t • S)`!
  have hfor_t : ∀ t : ℝ, 0 < t →
      mixedVolume (K + t • S) (L + t • S) (i - 1) * mixedVolume (K + t • S) (L + t • S) (i + 1) ≤
        mixedVolume (K + t • S) (L + t • S) i ^ 2 := by
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    set Kt := K + t • S
    set Lt := L + t • S
    have hKt_poly : IsPolytope Kt := by simpa [Kt, one_smul] using hK.smul_add_smul hSpoly 1 t
    have hLt_poly : IsPolytope Lt := by simpa [Lt, one_smul] using hL.smul_add_smul hSpoly 1 t
    have h0tS : (0 : Fin (k + 2) → ℝ) ∈ t • S :=
      ⟨0, interior_subset hS0, smul_zero t⟩
    have hKt0 : (0 : Fin (k + 2) → ℝ) ∈ interior Kt :=
      interior_mono (fun x hx => by simpa using Set.add_mem_add hx h0tS) hK0
    have hLt0 : (0 : Fin (k + 2) → ℝ) ∈ interior Lt :=
      interior_mono (fun x hx => by simpa using Set.add_mem_add hx h0tS) hL0
    have hKt_full : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin (k + 2) → ℝ)) (k + 2) Kt := by
      refine ⟨hKt_poly, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
      exact (interior_nonempty_iff_finrank_vectorSpan hKt_poly.isConvexBody.2.2
        hKt_poly.isConvexBody.1).mp ⟨0, hKt0⟩
    have hLt_full : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin (k + 2) → ℝ)) (k + 2) Lt := by
      refine ⟨hLt_poly, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
      exact (interior_nonempty_iff_finrank_vectorSpan hLt_poly.isConvexBody.2.2
        hLt_poly.isConvexBody.1).mp ⟨0, hLt0⟩
    have hKt_iso : StronglyIsomorphicIn (⊤ : Submodule ℝ (Fin (k + 2) → ℝ)) Kt S := by
      intro u _ _
      have hnf : normalFace Kt u = (1 : ℝ) • normalFace K u + t • normalFace S u := by
        have h1 : Kt = (1 : ℝ) • K + t • S := by simp [Kt]
        rw [h1]
        exact normalFace_smul_add_smul K S u one_pos ht
      have hneK := normalFace_nonempty hK.isConvexBody.2.1 hK.isConvexBody.1 u
      have hneS := normalFace_nonempty hSpoly.isConvexBody.2.1 hSpoly.isConvexBody.1 u
      rw [hnf, vectorSpan_smul_add_smul hneK hneS one_ne_zero ht.ne', sup_eq_right.mpr (hSref u)]
    have hLt_iso : StronglyIsomorphicIn (⊤ : Submodule ℝ (Fin (k + 2) → ℝ)) Lt S := by
      intro u _ _
      have hnf : normalFace Lt u = (1 : ℝ) • normalFace L u + t • normalFace S u := by
        have h1 : Lt = (1 : ℝ) • L + t • S := by simp [Lt]
        rw [h1]
        exact normalFace_smul_add_smul L S u one_pos ht
      have hneL := normalFace_nonempty hL.isConvexBody.2.1 hL.isConvexBody.1 u
      have hneS := normalFace_nonempty hSpoly.isConvexBody.2.1 hSpoly.isConvexBody.1 u
      have hLK_vspan : vectorSpan ℝ (normalFace L u) = vectorSpan ℝ (normalFace K u) :=
        vectorSpan_normalFace_eq_of_stronglyIsomorphicIn
          (stronglyIsomorphicIn_top_iff.mpr hKL.symm) hLfull hKfull Submodule.mem_top
      rw [hnf, vectorSpan_smul_add_smul hneL hneS one_ne_zero ht.ne', hLK_vspan,
        sup_eq_right.mpr (hSref u)]
    -- Apply `alexandrovFenchel_simple` with `P₀ = S`, `A = Kt`, `B = Lt`!
    set j : ℕ := i - 1
    let P : Fin k → Set (Fin (k + 2) → ℝ) := fun s => if s.1 < j then Lt else Kt
    have hP_full : ∀ s : Fin k, IsFullPolytopeIn (⊤ : Submodule ℝ (Fin (k + 2) → ℝ)) (k + 2) (P s) :=
      fun s => by dsimp only [P]; split_ifs <;> assumption
    have hP_iso : ∀ s : Fin k,
        StronglyIsomorphicIn (⊤ : Submodule ℝ (Fin (k + 2) → ℝ)) (P s) S := fun s => by
      dsimp only [P]; split_ifs <;> assumption
    have haf := alexandrovFenchel_simple hSfull hSsimple hKt_full hKt_iso hLt_full hLt_iso
      P hP_full hP_iso
    simp only [subspaceMixedVolume_top] at haf
    -- Identify the three `multiMixedVolume` terms with `mixedVolume Kt Lt (i - 1)`, `i`, `i + 1`.
    let LL : Fin (k + 2) → Set (Fin (k + 2) → ℝ) := Fin.cons Lt (Fin.cons Lt P)
    let KL : Fin (k + 2) → Set (Fin (k + 2) → ℝ) := Fin.cons Kt (Fin.cons Lt P)
    let KK : Fin (k + 2) → Set (Fin (k + 2) → ℝ) := Fin.cons Kt (Fin.cons Kt P)
    have hLL : multiMixedVolume LL = mixedVolume Kt Lt (i + 1) := by
      rw [← multiMixedVolume_eq_mixedVolume hKt_poly hLt_poly hi2]
      congr 1; funext s
      refine Fin.cases ?_ (fun r => Fin.cases ?_ (fun t' => ?_) r) s
      · simp [LL]
      · have h1 : (1 : ℕ) < i + 1 := by omega
        change Lt = if 1 < i + 1 then Lt else Kt
        simp [h1]
      · simp only [LL, Fin.cons_succ, P, Fin.val_succ]
        have hiff : t'.1 < j ↔ t'.1 + 1 + 1 < i + 1 := by omega
        simp [hiff]
    have hKL_eq : multiMixedVolume KL = mixedVolume Kt Lt i := by
      let σ : Equiv.Perm (Fin (k + 2)) :=
        { toFun := fun s => if h : s.1 ≤ k then ⟨s.1 + 1, by omega⟩ else 0
          invFun := fun s => if h : 0 < s.1 then ⟨s.1 - 1, by omega⟩ else ⟨k + 1, by omega⟩
          left_inv := fun ⟨sv, hsv⟩ => by
            ext; dsimp only
            by_cases h1 : sv ≤ k
            · simp only [h1, dite_true]
              have h2 : 0 < sv + 1 := by omega
              simp [h2]
            · simp only [h1, dite_false]
              have h2 : ¬(0 : ℕ) < (0 : Fin (k + 2)).1 := by simp
              simp only [h2, dite_false]; omega
          right_inv := fun ⟨sv, hsv⟩ => by
            ext; dsimp only
            by_cases h1 : 0 < sv
            · simp only [h1, dite_true]
              have h2 : sv - 1 ≤ k := by omega
              simp only [h2, dite_true]; omega
            · simp only [h1, dite_false]
              have h2 : ¬k + 1 ≤ k := by omega
              simp only [h2, dite_false, Fin.val_zero]; omega }
      rw [← multiMixedVolume_comp_equiv KL σ, ← multiMixedVolume_eq_mixedVolume hKt_poly hLt_poly (by omega)]
      congr 1; funext ⟨sv, hsv⟩
      change KL (σ ⟨sv, hsv⟩) = if sv < i then Lt else Kt
      by_cases hlast : sv ≤ k
      · have hσ : σ ⟨sv, hsv⟩ = ⟨sv + 1, by omega⟩ := by
          show (if h : sv ≤ k then (⟨sv + 1, by omega⟩ : Fin (k + 2)) else 0) = _
          simp only [hlast, dite_true]
        rw [hσ]
        cases sv with
        | zero =>
            have h0 : 0 < i := by omega
            change Lt = if 0 < i then Lt else Kt
            simp only [h0, ite_true]
        | succ s =>
            have hhs : (⟨s + 1 + 1, by omega⟩ : Fin (k + 2)) = (⟨s, by omega⟩ : Fin k).succ.succ := by
              ext; simp
            rw [hhs]
            simp only [KL, Fin.cons_succ, P]
            have hiff : s < j ↔ s + 1 < i := by omega
            simp [hiff]
      · have hσ : σ ⟨sv, hsv⟩ = 0 := by
          show (if h : sv ≤ k then (⟨sv + 1, by omega⟩ : Fin (k + 2)) else 0) = 0
          simp only [hlast, dite_false]
        rw [hσ]
        have hnot : ¬sv < i := by omega
        simp [KL, hnot]
    have hKK : multiMixedVolume KK = mixedVolume Kt Lt (i - 1) := by
      let σ : Equiv.Perm (Fin (k + 2)) :=
        { toFun := fun s => if h : s.1 < k then ⟨s.1 + 2, by omega⟩ else ⟨s.1 - k, by omega⟩
          invFun := fun s => if h : 2 ≤ s.1 then ⟨s.1 - 2, by omega⟩ else ⟨s.1 + k, by omega⟩
          left_inv := fun ⟨sv, hsv⟩ => by
            ext; dsimp only
            by_cases h1 : sv < k
            · simp only [h1, dite_true]
              have h2 : 2 ≤ sv + 2 := by omega
              simp [h2]
            · simp only [h1, dite_false]
              have h2 : ¬2 ≤ sv - k := by omega
              simp only [h2, dite_false]; omega
          right_inv := fun ⟨sv, hsv⟩ => by
            ext; dsimp only
            by_cases h1 : 2 ≤ sv
            · simp only [h1, dite_true]
              have h2 : sv - 2 < k := by omega
              simp only [h2, dite_true]; omega
            · simp only [h1, dite_false]
              have h2 : ¬sv + k < k := by omega
              simp only [h2, dite_false]; omega }
      rw [← multiMixedVolume_comp_equiv KK σ, ← multiMixedVolume_eq_mixedVolume hKt_poly hLt_poly (by omega)]
      congr 1; funext ⟨sv, hsv⟩
      change KK (σ ⟨sv, hsv⟩) = if sv < i - 1 then Lt else Kt
      by_cases hlt : sv < k
      · have hσ : σ ⟨sv, hsv⟩ = (⟨sv, hlt⟩ : Fin k).succ.succ := by
          ext
          show (if h : sv < k then (⟨sv + 2, by omega⟩ : Fin (k + 2)) else ⟨sv - k, by omega⟩).1 = _
          simp only [hlt, dite_true]; simp
        rw [hσ]; simp only [KK, Fin.cons_succ, P, j]
      · have hnot : ¬sv < i - 1 := by omega
        simp only [hnot, ite_false]
        have hσ : σ ⟨sv, hsv⟩ = ⟨sv - k, by omega⟩ := by
          show (if h : sv < k then (⟨sv + 2, by omega⟩ : Fin (k + 2)) else ⟨sv - k, by omega⟩) = _
          simp only [hlt, dite_false]
        rw [hσ]
        have hcases : sv - k = 0 ∨ sv - k = 1 := by omega
        rcases hcases with h0 | h1
        · have hfin : (⟨sv - k, by omega⟩ : Fin (k + 2)) = 0 := by ext; exact h0
          rw [hfin]; rfl
        · have hfin : (⟨sv - k, by omega⟩ : Fin (k + 2)) = (0 : Fin (k + 1)).succ := by
            ext; simpa using h1
          rw [hfin]; rfl
    change multiMixedVolume KK * multiMixedVolume LL ≤ multiMixedVolume KL ^ 2 at haf
    rwa [hKK, hLL, hKL_eq] at haf
  -- Pass to the limit `t → 0⁺`.
  have h1 := tendsto_mixedVolume_add_smul hK hL hSpoly (by omega : i - 1 ≤ n)
  have h2 := tendsto_mixedVolume_add_smul hK hL hSpoly hi2
  have h3 := tendsto_mixedVolume_add_smul hK hL hSpoly (by omega : i ≤ n)
  have hlhs := h1.mul h2
  have hrhs := h3.pow 2
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => hfor_t t ht)

/-- **Discharge of `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`**, completing the proof of
the Alexandrov–Fenchel inequality needed for `Headline`. -/
theorem alexandrovFenchelMixedVolumeInnerLowerUnitVolume :
    AlexandrovFenchelMixedVolumeInnerLowerUnitVolume :=
  fun n _ K L hK hL hK0 hL0 _ _ hKL i hi hin =>
    mixedVolume_mul_le_sq_of_stronglyIsomorphic_centered (by omega) hK hL hK0 hL0 hKL
      (by omega) (by omega)

end PolytopeApproximation

end PosetSharedMiddle
