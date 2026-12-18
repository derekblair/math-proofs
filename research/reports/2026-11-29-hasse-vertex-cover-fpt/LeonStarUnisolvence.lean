import Mathlib

namespace LeonStarUnisolvence

open scoped BigOperators
open Module

section Diagonal
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype ι] [DecidableEq ι]

/-- The coordinate map of a diagonal interpolation system, with the
diagonal factors divided out. -/
noncomputable def normalizedEval (ev : ι → V →ₗ[K] K) (d : ι → K) :
    V →ₗ[K] (ι → K) :=
  LinearMap.pi fun i => (d i)⁻¹ • ev i

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem normalizedEval_apply (ev : ι → V →ₗ[K] K) (d : ι → K)
    (v : V) (i : ι) : normalizedEval ev d v i = (d i)⁻¹ * ev i v := rfl

omit [Fintype ι] in
theorem normalizedEval_onColumns (ev : ι → V →ₗ[K] K) (v : ι → V) (d : ι → K)
    (hn : ∀ i, d i ≠ 0)
    (h : ∀ i j, ev i (v j) = if i = j then d i else 0) (j : ι) :
    normalizedEval ev d (v j) = Pi.single j 1 := by
  ext i
  by_cases e : i = j
  · subst i
    simp [h, hn]
  · simp [h, e]

theorem normalizedEval_surjective (ev : ι → V →ₗ[K] K) (v : ι → V) (d : ι → K)
    (hn : ∀ i, d i ≠ 0)
    (h : ∀ i j, ev i (v j) = if i = j then d i else 0) :
    Function.Surjective (normalizedEval ev d) := by
  intro a
  refine ⟨∑ j, a j • v j, ?_⟩
  rw [map_sum]
  simp only [map_smul, normalizedEval_onColumns ev v d hn h]
  ext i
  simp [Pi.single_apply]

theorem normalizedEval_injective [FiniteDimensional K V]
    (ev : ι → V →ₗ[K] K) (v : ι → V) (d : ι → K)
    (hn : ∀ i, d i ≠ 0)
    (h : ∀ i j, ev i (v j) = if i = j then d i else 0)
    (hdim : Module.finrank K V = Fintype.card ι) :
    Function.Injective (normalizedEval ev d) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (V₂ := ι → K) (by simpa using hdim)).2
  exact normalizedEval_surjective ev v d hn h

/-- The interpolation basis, whose original (unnormalized) vectors are `v i`. -/
noncomputable def diagonalBasis [FiniteDimensional K V]
    (ev : ι → V →ₗ[K] K) (v : ι → V) (d : ι → K)
    (hn : ∀ i, d i ≠ 0)
    (h : ∀ i j, ev i (v j) = if i = j then d i else 0)
    (hdim : Module.finrank K V = Fintype.card ι) : Basis ι K V :=
  Basis.ofEquivFun <| LinearEquiv.ofBijective (normalizedEval ev d)
    ⟨normalizedEval_injective ev v d hn h hdim, normalizedEval_surjective ev v d hn h⟩

theorem diagonalBasis_apply [FiniteDimensional K V]
    (ev : ι → V →ₗ[K] K) (v : ι → V) (d : ι → K)
    (hn : ∀ i, d i ≠ 0)
    (h : ∀ i j, ev i (v j) = if i = j then d i else 0)
    (hdim : Module.finrank K V = Fintype.card ι) (i : ι) :
    diagonalBasis ev v d hn h hdim i = v i := by
  let E := LinearEquiv.ofBijective (normalizedEval ev d)
    ⟨normalizedEval_injective ev v d hn h hdim, normalizedEval_surjective ev v d hn h⟩
  change (Basis.ofEquivFun E) i = v i
  rw [Basis.coe_ofEquivFun]
  apply E.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (normalizedEval_onColumns ev v d hn h i).symm

@[simp] theorem diagonalBasis_repr [FiniteDimensional K V]
    (ev : ι → V →ₗ[K] K) (v : ι → V) (d : ι → K)
    (hn : ∀ i, d i ≠ 0)
    (h : ∀ i j, ev i (v j) = if i = j then d i else 0)
    (hdim : Module.finrank K V = Fintype.card ι) (u : V) (i : ι) :
    (diagonalBasis ev v d hn h hdim).repr u i = (d i)⁻¹ * ev i u := by
  exact Basis.ofEquivFun_repr_apply _ _ _

/-- Unnormalized evaluations still uniquely specify a vector. -/
theorem eval_injective [FiniteDimensional K V]
    (ev : ι → V →ₗ[K] K) (v : ι → V) (d : ι → K)
    (hn : ∀ i, d i ≠ 0)
    (h : ∀ i j, ev i (v j) = if i = j then d i else 0)
    (hdim : Module.finrank K V = Fintype.card ι) :
    Function.Injective (fun u i => ev i u) := by
  intro u w eq
  apply normalizedEval_injective ev v d hn h hdim
  ext i
  simp only [normalizedEval_apply]
  have hi : ev i u = ev i w := congrFun eq i
  rw [hi]
end Diagonal

section Layer
variable {K V ι ρ : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Fintype ι] [DecidableEq ι]
variable [Fintype ρ] [DecidableEq ρ]

/-- If each evaluation point has a nonsingular square layer, its homogeneous
equations have only the zero vector of interpolated forms. -/
theorem layerKernel_zero
    (ev : ι → V →ₗ[K] K) (v : ι → V) (d : ι → K)
    (hn : ∀ i, d i ≠ 0)
    (h : ∀ i j, ev i (v j) = if i = j then d i else 0)
    (hdim : Module.finrank K V = Fintype.card ι)
    (D : ι → Matrix ρ ρ K) (hdet : ∀ i, (D i).det ≠ 0)
    (F : ρ → V) (hF : ∀ i, (D i).mulVec (fun r => ev i (F r)) = 0) :
    F = 0 := by
  have hev := eval_injective ev v d hn h hdim
  have hpoint (i : ι) : (fun r => ev i (F r)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (hdet i) (hF i)
  ext r
  apply hev
  funext i
  have hz := congrFun (hpoint i) r
  simpa using hz

/-- To prove a map surjective it suffices to embed its dual kernel into an
interpolation model with trivial pointwise layer kernels.  The construction of
the embedding and derivation of the pointwise equations are independent premises. -/
theorem surjective_of_dualLayers
    {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (L : U →ₗ[K] W) (F : Module.Dual K W →ₗ[K] (ρ → V))
    (hF : Function.Injective F)
    (ev : ι → V →ₗ[K] K) (v : ι → V) (d : ι → K)
    (hn : ∀ i, d i ≠ 0)
    (h : ∀ i j, ev i (v j) = if i = j then d i else 0)
    (hdim : Module.finrank K V = Fintype.card ι)
    (D : ι → Matrix ρ ρ K) (hdet : ∀ i, (D i).det ≠ 0)
    (hker : ∀ φ : Module.Dual K W, L.dualMap φ = 0 →
      ∀ i, (D i).mulVec (fun r => ev i (F φ r)) = 0) :
    Function.Surjective L := by
  apply LinearMap.dualMap_injective_iff.mp
  rw [← LinearMap.ker_eq_bot]
  refine le_antisymm ?_ bot_le
  intro φ hφ
  rw [Submodule.mem_bot]
  apply hF
  rw [map_zero]
  exact layerKernel_zero ev v d hn h hdim D hdet (F φ)
    (hker φ (LinearMap.mem_ker.mp hφ))

end Layer

section Products
variable {K V ι α : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype ι] [DecidableEq ι] [DecidableEq α]

omit [Fintype ι] in
/-- With distinct equal-cardinality zero sets, complementary products have
nonzero diagonal values and zero off-diagonal values. -/
theorem starProducts_diagonal (U : Finset α) (A : ι → Finset α) (f : ι → α → K)
    (hinj : Function.Injective A) (hsub : ∀ i, A i ⊆ U)
    (hcard : ∀ i j, (A i).card = (A j).card)
    (hzero : ∀ i a, a ∈ A i → f i a = 0)
    (hnz : ∀ i a, a ∈ U \ A i → f i a ≠ 0) :
    (∀ i, ∏ a ∈ U \ A i, f i a ≠ 0) ∧
    (∀ i j, (∏ a ∈ U \ A j, f i a) =
      if i = j then (∏ a ∈ U \ A i, f i a) else 0) := by
  constructor
  · intro i
    exact Finset.prod_ne_zero_iff.mpr (hnz i)
  · intro i j
    by_cases hij : i = j
    · subst j
      simp
    · simp only [hij, ite_false]
      have hnot : ¬ A i ⊆ A j := by
        intro h
        exact hij (hinj (Finset.eq_of_subset_of_card_le h (hcard j i).le))
      obtain ⟨a, hai, haj⟩ := Finset.not_subset.mp hnot
      apply Finset.prod_eq_zero (i := a)
      · simp [hsub i hai, haj]
      · exact hzero i a hai

/-- Direct product-form unisolvence, with dimension and the evaluation rule
as hypotheses. -/
theorem starProducts_eval_injective [FiniteDimensional K V]
    (ev : ι → V →ₗ[K] K) (v : ι → V)
    (U : Finset α) (A : ι → Finset α) (f : ι → α → K)
    (hinj : Function.Injective A) (hsub : ∀ i, A i ⊆ U)
    (hcard : ∀ i j, (A i).card = (A j).card)
    (hzero : ∀ i a, a ∈ A i → f i a = 0)
    (hnz : ∀ i a, a ∈ U \ A i → f i a ≠ 0)
    (heval : ∀ i j, ev i (v j) = ∏ a ∈ U \ A j, f i a)
    (hdim : Module.finrank K V = Fintype.card ι) :
    Function.Injective (fun u i => ev i u) := by
  obtain ⟨h1, h2⟩ := starProducts_diagonal U A f hinj hsub hcard hzero hnz
  apply eval_injective ev v _ h1 _ hdim
  intro i j
  exact (heval i j).trans (h2 i j)

end Products

#print axioms normalizedEval_onColumns
#print axioms normalizedEval_surjective
#print axioms normalizedEval_injective
#print axioms diagonalBasis_apply
#print axioms diagonalBasis_repr
#print axioms eval_injective
#print axioms layerKernel_zero
#print axioms surjective_of_dualLayers
#print axioms starProducts_diagonal
#print axioms starProducts_eval_injective
end LeonStarUnisolvence
