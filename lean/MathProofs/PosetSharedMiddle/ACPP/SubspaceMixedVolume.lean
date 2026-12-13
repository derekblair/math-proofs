import MathProofs.PosetSharedMiddle.ACPP.MultiMixedVolume

/-!
# Orthonormal frames and intrinsic mixed volumes on subspaces

To apply the combinatorial atlas induction of [CP22, §§6.2–6.5] across facets `F⟨i⟩ ⊂ W⟨i⟩` and
ridges `F⟨ij⟩ ⊂ W⟨ij⟩` without accumulating projection Jacobians, this module defines intrinsic
Euclidean volumes and mixed volumes on any `m`-dimensional linear subspace `W ≤ (Fin n → ℝ)`.

* `OrthonormalFrame W`: an orthonormal basis `vec : Fin m → (Fin n → ℝ)` of `W` with respect to
  `dotProduct`, giving coordinate projection `coord : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)` and isometric
  embedding `embed : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)`.
* `exists_orthonormalFrame`: every `m`-dimensional subspace `W ≤ (Fin n → ℝ)` admits an
  orthonormal frame (by Gram–Schmidt induction on `m`).
* `OrthonormalFrame.changeEquiv`: two orthonormal frames of `W` differ by an orthogonal linear
  equivalence of `Fin m → ℝ` of determinant `±1` (`abs_det_changeEquiv`), so the volumes and
  mixed volumes of coordinate projections are independent of the frame.
* `subspaceVolume` and `subspaceMixedVolume`: intrinsic `m`-dimensional Euclidean volume and mixed
  volume on `W`, invariant under translations in `ℝⁿ` (including shifts orthogonal to `W`),
  symmetric, nonnegative, multilinear, satisfying Minkowski's theorem on `W`, and agreeing with
  `volume` and `multiMixedVolume` when `W = ⊤`.
* `volume_pyramid_coord_cons`: extending an orthonormal frame of `W ⊓ u⊥` by a unit normal `u ∈ W`
  gives `vol_{m+1}(pyramid F) = (c / (m + 1)) vol_m(F)` with no Jacobian factor.

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §6.2:
"Let `W ⊆ ℝⁿ` be a linear subspace of dimension `dim(W) = m ≥ 1`." "Denote by `W⟨i⟩` the
hyperplane in `W` that contains the origin `0 ∈ W`, and is orthogonal to `u⟨i⟩`." "By a slight
abuse of notation, we write `V(F₁⟨i⟩, …, F_{m-1}⟨i⟩)` to denote the `(m - 1)`-dimensional mixed
volume of the facets translated into the `(m - 1)`-dimensional subspace `W⟨i⟩`. Similarly, for
every `(i, j) ∈ J`, we write `V(F₁⟨ij⟩, …, F_{m-2}⟨ij⟩)` to denote the `(m - 2)`-dimensional mixed
volume of the faces translated into the `(m - 2)`-dimensional subspace `W⟨i⟩ ∩ W⟨j⟩`."
-/

namespace PosetSharedMiddle

open MeasureTheory Set Finset Matrix
open scoped Pointwise

/-! ### Orthonormal frames of a subspace of `Fin n → ℝ` -/

section OrthonormalFrame

/-- An orthonormal frame of a linear subspace `W ≤ (Fin n → ℝ)` of dimension `m`. -/
structure OrthonormalFrame {n m : ℕ} (W : Submodule ℝ (Fin n → ℝ)) where
  vec : Fin m → (Fin n → ℝ)
  mem : ∀ i, vec i ∈ W
  dot : ∀ i j, vec i ⬝ᵥ vec j = if i = j then 1 else 0
  span_eq : Submodule.span ℝ (Set.range vec) = W

namespace OrthonormalFrame

variable {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}

/-- The vectors of an orthonormal frame are linearly independent. -/
theorem linearIndependent (f : OrthonormalFrame (m := m) W) : LinearIndependent ℝ f.vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : f.vec i ⬝ᵥ (∑ j : Fin m, g j • f.vec j) = 0 := by rw [hg, dotProduct_zero]
  rw [dotProduct_sum] at h0
  have hterm : ∀ j : Fin m, f.vec i ⬝ᵥ (g j • f.vec j) = if j = i then g i else 0 := fun j => by
    rw [dotProduct_smul, smul_eq_mul, f.dot i j]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      simp [hij, hji]
  simp_rw [hterm] at h0
  simpa using h0

/-- The dimension of `W` equals the length `m` of any orthonormal frame of `W`. -/
theorem finrank_eq (f : OrthonormalFrame (m := m) W) : Module.finrank ℝ W = m := by
  rw [← f.span_eq, finrank_span_eq_card f.linearIndependent, Fintype.card_fin]

/-- The orthogonal coordinate projection `(Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)` onto the frame `f`. -/
def coord (f : OrthonormalFrame (m := m) W) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := f.vec i ⬝ᵥ x
  map_add' x y := by funext i; exact dotProduct_add (f.vec i) x y
  map_smul' r x := by funext i; exact dotProduct_smul r (f.vec i) x

theorem coord_apply (f : OrthonormalFrame (m := m) W) (x : Fin n → ℝ) (i : Fin m) :
    f.coord x i = f.vec i ⬝ᵥ x := rfl

/-- The isometric embedding `(Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)` into `W`. -/
def embed (f : OrthonormalFrame (m := m) W) : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y := ∑ i : Fin m, y i • f.vec i
  map_add' y z := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem embed_apply (f : OrthonormalFrame (m := m) W) (y : Fin m → ℝ) :
    f.embed y = ∑ i : Fin m, y i • f.vec i := rfl

theorem embed_mem (f : OrthonormalFrame (m := m) W) (y : Fin m → ℝ) : f.embed y ∈ W := by
  rw [embed_apply]
  exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W (y i) (f.mem i)

theorem coord_embed (f : OrthonormalFrame (m := m) W) (y : Fin m → ℝ) :
    f.coord (f.embed y) = y := by
  funext i
  rw [coord_apply, embed_apply, dotProduct_sum]
  have hterm : ∀ j : Fin m, f.vec i ⬝ᵥ (y j • f.vec j) = if j = i then y i else 0 := fun j => by
    rw [dotProduct_smul, smul_eq_mul, f.dot i j]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      simp [hij, hji]
  simp_rw [hterm]
  simp

theorem embed_coord (f : OrthonormalFrame (m := m) W) {x : Fin n → ℝ} (hx : x ∈ W) :
    f.embed (f.coord x) = x := by
  rw [← f.span_eq] at hx
  induction hx using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      rw [embed_apply]
      have hterm : ∀ i : Fin m, f.coord (f.vec j) i • f.vec i =
          if i = j then f.vec j else 0 := fun i => by
        rw [coord_apply, f.dot i j]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      simp_rw [hterm]
      simp
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]
  | smul r x _ ihx => rw [map_smul, map_smul, ihx]

theorem dot_embed (f : OrthonormalFrame (m := m) W) (y z : Fin m → ℝ) :
    f.embed y ⬝ᵥ f.embed z = y ⬝ᵥ z := by
  rw [embed_apply, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, smul_eq_mul, ← coord_apply, f.coord_embed z]

theorem dot_coord (f : OrthonormalFrame (m := m) W) {u : Fin n → ℝ} (hu : u ∈ W)
    (x : Fin n → ℝ) : f.coord u ⬝ᵥ f.coord x = u ⬝ᵥ x := by
  conv_rhs => rw [← f.embed_coord hu]
  rw [embed_apply, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, smul_eq_mul, coord_apply, coord_apply]

theorem coord_injOn (f : OrthonormalFrame (m := m) W) : Set.InjOn f.coord W := by
  intro x hx y hy hxy
  rw [← f.embed_coord hx, ← f.embed_coord hy, hxy]

theorem coord_eq_zero_iff (f : OrthonormalFrame (m := m) W) {x : Fin n → ℝ} (hx : x ∈ W) :
    f.coord x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← f.embed_coord hx, h, map_zero]
  · rintro rfl; exact map_zero _

theorem coord_add_orth (f : OrthonormalFrame (m := m) W) (x : Fin n → ℝ) {w : Fin n → ℝ}
    (hw : ∀ v ∈ W, v ⬝ᵥ w = 0) : f.coord (x + w) = f.coord x := by
  funext i
  rw [coord_apply, coord_apply, dotProduct_add, hw (f.vec i) (f.mem i), add_zero]

theorem sub_embed_coord_orth (f : OrthonormalFrame (m := m) W) (x : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : v ∈ W) : v ⬝ᵥ (x - f.embed (f.coord x)) = 0 := by
  rw [dotProduct_sub, ← f.dot_coord hv x, ← f.dot_coord hv (f.embed (f.coord x)),
    f.coord_embed, sub_self]

/-- Coordinate projection preserves faces in directions `u ∈ W`. -/
theorem normalFace_coord (f : OrthonormalFrame (m := m) W) {u : Fin n → ℝ} (hu : u ∈ W)
    (K : Set (Fin n → ℝ)) :
    normalFace (f.coord '' K) (f.coord u) = f.coord '' normalFace K u := by
  ext y
  simp only [normalFace, Set.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hmax⟩
    refine ⟨x, ⟨hx, fun z hz => ?_⟩, rfl⟩
    have h := hmax (f.coord z) ⟨z, hz, rfl⟩
    rwa [f.dot_coord hu z, f.dot_coord hu x] at h
  · rintro ⟨x, ⟨hx, hmax⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [f.dot_coord hu z, f.dot_coord hu x]
    exact hmax z hz

/-- Coordinate projection preserves the support function in directions `u ∈ W`. -/
theorem support_coord (f : OrthonormalFrame (m := m) W) {u : Fin n → ℝ} (hu : u ∈ W)
    (K : Set (Fin n → ℝ)) :
    support (f.coord '' K) (f.coord u) = support K u := by
  unfold support
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (f.dot_coord hu x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f.coord x, ⟨x, hx, rfl⟩, f.dot_coord hu x⟩

/-- Coordinate projection preserves `finrank (vectorSpan S)` for sets whose affine hull lies in
`W`. -/
theorem finrank_vectorSpan_coord (f : OrthonormalFrame (m := m) W) {S : Set (Fin n → ℝ)}
    (hS : vectorSpan ℝ S ≤ W) :
    Module.finrank ℝ (vectorSpan ℝ (f.coord '' S)) = Module.finrank ℝ (vectorSpan ℝ S) := by
  have hmap : vectorSpan ℝ (f.coord '' S) = Submodule.map f.coord (vectorSpan ℝ S) := by
    have h := AffineMap.map_vectorSpan (k := ℝ) f.coord.toAffineMap (s := S)
    rw [LinearMap.coe_toAffineMap] at h
    exact h.symm
  have hrange : LinearMap.range (f.coord ∘ₗ (vectorSpan ℝ S).subtype) =
      Submodule.map f.coord (vectorSpan ℝ S) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hinj : Function.Injective (f.coord ∘ₗ (vectorSpan ℝ S).subtype) := by
    intro x y hxy
    exact Subtype.ext (f.coord_injOn (hS x.2) (hS y.2) hxy)
  rw [hmap, ← hrange]
  exact LinearMap.finrank_range_of_inj hinj

/-- A convex nonempty set with `vectorSpan ℝ K ≤ W` projects to a set with nonempty interior in
`Fin m → ℝ` iff `dim K = m`. -/
theorem interior_coord_nonempty_iff (f : OrthonormalFrame (m := m) W) {K : Set (Fin n → ℝ)}
    (hKc : Convex ℝ K) (hKne : K.Nonempty) (hKW : vectorSpan ℝ K ≤ W) :
    (interior (f.coord '' K)).Nonempty ↔ Module.finrank ℝ (vectorSpan ℝ K) = m := by
  rw [interior_nonempty_iff_finrank_vectorSpan_fin (hKc.linear_image f.coord) (hKne.image f.coord),
    f.finrank_vectorSpan_coord hKW]

/-- Change of orthonormal frame: `g.coord ∘ₗ f.embed : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)`. -/
def changeEquiv (f g : OrthonormalFrame (m := m) W) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
  LinearEquiv.ofLinearMap (g.coord ∘ₗ f.embed) (f.coord ∘ₗ g.embed)
    (LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [f.embed_coord (g.embed_mem y), g.coord_embed])
    (LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [g.embed_coord (f.embed_mem y), f.coord_embed])

theorem changeEquiv_coord (f g : OrthonormalFrame (m := m) W) (x : Fin n → ℝ) :
    f.changeEquiv g (f.coord x) = g.coord x := by
  change g.coord (f.embed (f.coord x)) = g.coord x
  have hsub : x = f.embed (f.coord x) + (x - f.embed (f.coord x)) := by abel
  conv_rhs => rw [hsub]
  rw [g.coord_add_orth (f.embed (f.coord x)) (fun v hv => f.sub_embed_coord_orth x hv)]

theorem changeEquiv_image (f g : OrthonormalFrame (m := m) W) (S : Set (Fin n → ℝ)) :
    (f.changeEquiv g : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) '' (f.coord '' S) = g.coord '' S := by
  ext y
  simp only [Set.mem_image, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (f.changeEquiv_coord g x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f.coord x, ⟨x, hx, rfl⟩, f.changeEquiv_coord g x⟩

/-- The change-of-frame equivalence between two orthonormal frames is orthogonal, so its
determinant has absolute value `1`. -/
theorem abs_det_changeEquiv (f g : OrthonormalFrame (m := m) W) :
    |LinearMap.det (f.changeEquiv g : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))| = 1 := by
  classical
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := (f.changeEquiv g : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
  have hTdot : ∀ y z : Fin m → ℝ, T y ⬝ᵥ T z = y ⬝ᵥ z := fun y z => by
    change g.coord (f.embed y) ⬝ᵥ g.coord (f.embed z) = y ⬝ᵥ z
    rw [g.dot_coord (f.embed_mem y) (f.embed z), f.dot_embed y z]
  let M : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' T
  have hM : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcol : ∀ k l, M l k = T (Pi.single k 1) l := fun k l => by
      simp [M, LinearMap.toMatrix'_apply]
    have hsum : (∑ k : Fin m, Mᵀ i k * M k j) = T (Pi.single i 1) ⬝ᵥ T (Pi.single j 1) := by
      simp only [Matrix.transpose_apply, dotProduct]
      refine Finset.sum_congr rfl fun k _ => by rw [hcol i k, hcol j k]
    rw [hsum, hTdot]
    simp only [dotProduct, Pi.single_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, eq_comm]
  have hdet2 : (LinearMap.det T) ^ 2 = 1 := by
    have h1 : LinearMap.det T = Matrix.det M := (LinearMap.det_toMatrix' T).symm
    calc (LinearMap.det T) ^ 2 = M.det * M.det := by rw [h1, sq]
      _ = Mᵀ.det * M.det := by rw [Matrix.det_transpose]
      _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
      _ = 1 := by rw [hM, Matrix.det_one]
  have habs2 : |LinearMap.det T| ^ 2 = 1 ^ 2 := by rw [sq_abs, hdet2, one_pow]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp habs2

/-- The standard orthonormal frame of `⊤ : Submodule ℝ (Fin n → ℝ)`. -/
def std (n : ℕ) : OrthonormalFrame (m := n) (⊤ : Submodule ℝ (Fin n → ℝ)) where
  vec i := Pi.single i (1 : ℝ)
  mem _ := Submodule.mem_top
  dot i j := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [dotProduct, Pi.single_apply, hij, eq_comm]
  span_eq := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (x i) (Submodule.subset_span ⟨i, rfl⟩)

theorem std_coord (n : ℕ) (x : Fin n → ℝ) : (std n).coord x = x := by
  funext i
  simp [std, coord_apply]

/-- Extending an orthonormal frame of `W ⊓ ker(⟨u, ·⟩)` by a unit vector `u ∈ W`. -/
def cons {u : Fin n → ℝ} (huW : u ∈ W) (hu1 : u ⬝ᵥ u = 1)
    (f : OrthonormalFrame (m := m) (W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u))) :
    OrthonormalFrame (m := m + 1) W where
  vec := Fin.cons u f.vec
  mem i := Fin.cases huW (fun k => (f.mem k).1) i
  dot i j := by
    have hu_orth : ∀ k : Fin m, u ⬝ᵥ f.vec k = 0 := fun k =>
      LinearMap.mem_ker.mp (f.mem k).2
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [hu1]
    · simp [hu_orth j', (Fin.succ_ne_zero j').symm]
    · rw [Fin.cons_succ, Fin.cons_zero, dotProduct_comm, hu_orth i']
      simp [Fin.succ_ne_zero]
    · simp [f.dot i' j']
  span_eq := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Fin.cases huW (fun k => (f.mem k).1) i
    · let v : Fin (m + 1) → (Fin n → ℝ) := Fin.cons u f.vec
      have hli : LinearIndependent ℝ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hu_orth : ∀ k : Fin m, u ⬝ᵥ f.vec k = 0 := fun k =>
          LinearMap.mem_ker.mp (f.mem k).2
        have hdot : ∀ a b : Fin (m + 1), v a ⬝ᵥ v b = if a = b then 1 else 0 := fun a b => by
          refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
          · simp [v, hu1]
          · simp [v, hu_orth b', (Fin.succ_ne_zero b').symm]
          · dsimp only [v]
            rw [Fin.cons_succ, Fin.cons_zero, dotProduct_comm, hu_orth a']
            simp [Fin.succ_ne_zero]
          · simp [v, f.dot a' b']
        have h0 : v i ⬝ᵥ (∑ j : Fin (m + 1), g j • v j) = 0 := by
          rw [hg, dotProduct_zero]
        rw [dotProduct_sum] at h0
        have hterm : ∀ j : Fin (m + 1),
            v i ⬝ᵥ (g j • v j) = if j = i then g i else 0 := fun j => by
          rw [dotProduct_smul, smul_eq_mul, hdot i j]
          by_cases hji : j = i
          · subst hji; simp
          · have hij : i ≠ j := Ne.symm hji
            simp [hij, hji]
        simp_rw [hterm] at h0
        simpa using h0
      rw [finrank_span_eq_card hli, Fintype.card_fin]
      -- compute `finrank W = m + 1` via rank-nullity on `⟨u, ·⟩` restricted to `W`
      let φ : W →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ u).comp W.subtype
      have hsurj : Function.Surjective φ := fun c =>
        ⟨⟨c • u, Submodule.smul_mem W c huW⟩, by
          show u ⬝ᵥ (c • u) = c
          rw [dotProduct_smul, smul_eq_mul, hu1, mul_one]⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrn
      have hker : Module.finrank ℝ (LinearMap.ker φ) =
          Module.finrank ℝ (W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u) : Submodule ℝ (Fin n → ℝ)) := by
        let e : LinearMap.ker φ ≃ₗ[ℝ] ↥(W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u)) :=
          { toFun := fun x => ⟨x.1.1, x.1.2, LinearMap.mem_ker.mp x.2⟩
            invFun := fun y => ⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.mpr y.2.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact e.finrank_eq
      rw [hker, f.finrank_eq] at hrn
      omega

theorem coord_cons_zero {u : Fin n → ℝ} (huW : u ∈ W) (hu1 : u ⬝ᵥ u = 1)
    (f : OrthonormalFrame (m := m) (W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u)))
    (x : Fin n → ℝ) : (f.cons huW hu1).coord x 0 = u ⬝ᵥ x := rfl

theorem removeNth_zero_coord_cons {u : Fin n → ℝ} (huW : u ∈ W) (hu1 : u ⬝ᵥ u = 1)
    (f : OrthonormalFrame (m := m) (W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u)))
    (x : Fin n → ℝ) : Fin.removeNth 0 ((f.cons huW hu1).coord x) = f.coord x := by
  funext k
  rfl

theorem coord_cons_self {u : Fin n → ℝ} (huW : u ∈ W) (hu1 : u ⬝ᵥ u = 1)
    (f : OrthonormalFrame (m := m) (W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u))) :
    (f.cons huW hu1).coord u = Pi.single 0 (1 : ℝ) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [coord_cons_zero, hu1]
  · change f.vec k ⬝ᵥ u = (Pi.single (0 : Fin (m + 1)) (1 : ℝ) : Fin (m + 1) → ℝ) k.succ
    have hk : u ⬝ᵥ f.vec k = 0 := LinearMap.mem_ker.mp (f.mem k).2
    rw [dotProduct_comm, hk]
    simp [Fin.succ_ne_zero]

end OrthonormalFrame

/-- For a nonzero vector `u ∈ W`, `W ⊓ ker(⟨u, ·⟩)` has dimension `finrank W - 1`. -/
theorem finrank_inf_ker_dotProduct {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) {u : Fin n → ℝ}
    (huW : u ∈ W) (hu0 : u ≠ 0) :
    Module.finrank ℝ (W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u) : Submodule ℝ (Fin n → ℝ)) =
      Module.finrank ℝ W - 1 := by
  have huu : u ⬝ᵥ u ≠ 0 := fun h => hu0 (dotProduct_self_eq_zero.mp h)
  let φ : W →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ u).comp W.subtype
  have hsurj : Function.Surjective φ := fun c =>
    ⟨⟨(c / (u ⬝ᵥ u)) • u, Submodule.smul_mem W _ huW⟩, by
      show u ⬝ᵥ ((c / (u ⬝ᵥ u)) • u) = c
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ huu]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrn
  have hker : Module.finrank ℝ (LinearMap.ker φ) =
      Module.finrank ℝ (W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u) : Submodule ℝ (Fin n → ℝ)) := by
    let e : LinearMap.ker φ ≃ₗ[ℝ] ↥(W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u)) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, LinearMap.mem_ker.mp x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.mpr y.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  omega

/-- Every `m`-dimensional subspace `W ≤ (Fin n → ℝ)` has an orthonormal frame (Gram–Schmidt). -/
theorem exists_orthonormalFrame {n : ℕ} :
    ∀ {m : ℕ} (W : Submodule ℝ (Fin n → ℝ)), Module.finrank ℝ W = m →
      Nonempty (OrthonormalFrame (m := m) W) := by
  intro m
  induction m with
  | zero =>
      intro W hm
      have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hm
      refine ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩⟩
      rw [hbot]
      simp
  | succ m ih =>
      intro W hm
      have hne : W ≠ ⊥ := fun h => by
        rw [h, finrank_bot] at hm
        omega
      obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hvv : 0 < v ⬝ᵥ v := by
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hv0
        exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
          ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
      set r := Real.sqrt (v ⬝ᵥ v) with hr_def
      have hr : 0 < r := Real.sqrt_pos.mpr hvv
      set u : Fin n → ℝ := r⁻¹ • v with hu_def
      have huW : u ∈ W := Submodule.smul_mem W r⁻¹ hvW
      have hu1 : u ⬝ᵥ u = 1 := by
        rw [hu_def, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have hsq : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvv.le
        field_simp [hr.ne']
        exact hsq.symm
      have hu0 : u ≠ 0 := fun h => by rw [h, dotProduct_zero] at hu1; norm_num at hu1
      have hW' : Module.finrank ℝ
          (W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u) : Submodule ℝ (Fin n → ℝ)) = m := by
        rw [finrank_inf_ker_dotProduct W huW hu0, hm]
        omega
      obtain ⟨f'⟩ := ih _ hW'
      exact ⟨f'.cons huW hu1⟩

end OrthonormalFrame

/-! ### Intrinsic Euclidean volume and mixed volume on a subspace -/

section SubspaceMeasure

/-- **Intrinsic Euclidean volume** of a set `K ⊆ Fin n → ℝ` projected onto a linear subspace
`W ≤ (Fin n → ℝ)` (of dimension `finrank ℝ W`). Independent of the orthonormal frame
(`subspaceVolume_eq_of_frame`). -/
noncomputable def subspaceVolume {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (K : Set (Fin n → ℝ)) : ℝ :=
  (volume ((exists_orthonormalFrame W rfl).some.coord '' K)).toReal

/-- **Intrinsic `m`-dimensional Euclidean mixed volume** `V_W(P_1, …, P_m)` on a subspace
`W ≤ (Fin n → ℝ)` (returns `0` when `Module.finrank ℝ W ≠ m`). Independent of the orthonormal
frame (`subspaceMixedVolume_eq_of_frame`). -/
noncomputable def subspaceMixedVolume {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (m : ℕ)
    (P : Fin m → Set (Fin n → ℝ)) : ℝ :=
  by
    classical
    exact if h : Module.finrank ℝ W = m then
      multiMixedVolume (fun k => (exists_orthonormalFrame W h).some.coord '' P k)
    else 0

theorem volume_coord_eq_of_frame {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    (f g : OrthonormalFrame (m := m) W) (K : Set (Fin n → ℝ)) :
    volume (f.coord '' K) = volume (g.coord '' K) := by
  rw [← f.changeEquiv_image g K, Measure.addHaar_image_linearMap volume _ _,
    f.abs_det_changeEquiv g, ENNReal.ofReal_one, one_mul]

theorem subspaceVolume_eq_of_frame {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    (f : OrthonormalFrame (m := m) W) (K : Set (Fin n → ℝ)) :
    subspaceVolume W K = (volume (f.coord '' K)).toReal := by
  unfold subspaceVolume
  have hm : Module.finrank ℝ W = m := f.finrank_eq
  subst hm
  rw [volume_coord_eq_of_frame _ f K]

theorem subspaceMixedVolume_eq_of_frame {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    (f : OrthonormalFrame (m := m) W) (P : Fin m → Set (Fin n → ℝ)) :
    subspaceMixedVolume W m P = multiMixedVolume (fun k => f.coord '' P k) := by
  classical
  unfold subspaceMixedVolume
  have hm : Module.finrank ℝ W = m := f.finrank_eq
  simp only [hm, dite_true]
  set g := (exists_orthonormalFrame W hm).some
  have h : (fun k => g.coord '' P k) =
      fun k => (f.changeEquiv g) '' (f.coord '' P k) := by
    funext k
    exact (f.changeEquiv_image g (P k)).symm
  rw [h, multiMixedVolume_image (f.changeEquiv g), f.abs_det_changeEquiv g, one_mul]

theorem subspaceVolume_nonneg {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (K : Set (Fin n → ℝ)) :
    0 ≤ subspaceVolume W K :=
  ENNReal.toReal_nonneg

theorem subspaceVolume_top {n : ℕ} (K : Set (Fin n → ℝ)) :
    subspaceVolume (⊤ : Submodule ℝ (Fin n → ℝ)) K = (volume K).toReal := by
  rw [subspaceVolume_eq_of_frame (OrthonormalFrame.std n)]
  have himg : (OrthonormalFrame.std n).coord '' K = K := by
    ext y
    simp [OrthonormalFrame.std_coord]
  rw [himg]

theorem subspaceVolume_zero_dim {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (hm : Module.finrank ℝ W = 0) {K : Set (Fin n → ℝ)} (hK : K.Nonempty) :
    subspaceVolume W K = 1 := by
  obtain ⟨f⟩ := exists_orthonormalFrame W hm
  rw [subspaceVolume_eq_of_frame f]
  obtain ⟨x, hx⟩ := hK
  have huniv : f.coord '' K = univ :=
    eq_univ_of_forall fun y => Subsingleton.elim (f.coord x) y ▸ ⟨x, hx, rfl⟩
  rw [huniv]
  simp [volume_pi]

theorem subspaceVolume_add_singleton {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (K : Set (Fin n → ℝ)) (p : Fin n → ℝ) :
    subspaceVolume W (K + {p}) = subspaceVolume W K := by
  obtain ⟨f⟩ := exists_orthonormalFrame W rfl
  rw [subspaceVolume_eq_of_frame f, subspaceVolume_eq_of_frame f]
  have himg : f.coord '' (K + {p}) = f.coord '' K + {f.coord p} := by
    simpa using image_smul_add_smul f.coord 1 1 K {p}
  rw [himg, volume_add_singleton]

theorem subspaceVolume_pos_of_finrank {n m : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (hm : Module.finrank ℝ W = m) {K : Set (Fin n → ℝ)} (hK : IsPolytope K)
    (hKW : vectorSpan ℝ K ≤ W) (hdim : Module.finrank ℝ (vectorSpan ℝ K) = m) :
    0 < subspaceVolume W K := by
  obtain ⟨f⟩ := exists_orthonormalFrame W hm
  rw [subspaceVolume_eq_of_frame f]
  have hint : (interior (f.coord '' K)).Nonempty :=
    (f.interior_coord_nonempty_iff hK.isConvexBody.2.2 hK.isConvexBody.1 hKW).mpr hdim
  have hpos : 0 < volume (f.coord '' K) := Measure.measure_pos_of_nonempty_interior volume hint
  have hfin : volume (f.coord '' K) ≠ ⊤ := (hK.image f.coord).isConvexBody.2.1.measure_lt_top.ne
  exact ENNReal.toReal_pos hpos.ne' hfin

theorem subspaceMixedVolume_zero_dim {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (hm : Module.finrank ℝ W = 0) (P : Fin 0 → Set (Fin n → ℝ)) :
    subspaceMixedVolume W 0 P = 1 := by
  obtain ⟨f⟩ := exists_orthonormalFrame W hm
  rw [subspaceMixedVolume_eq_of_frame f, multiMixedVolume_zero_dim]

theorem subspaceMixedVolume_top {n : ℕ} (P : Fin n → Set (Fin n → ℝ)) :
    subspaceMixedVolume (⊤ : Submodule ℝ (Fin n → ℝ)) n P = multiMixedVolume P := by
  rw [subspaceMixedVolume_eq_of_frame (OrthonormalFrame.std n)]
  congr 1
  funext k
  ext y
  simp [OrthonormalFrame.std_coord]

theorem subspaceMixedVolume_comp_equiv {n m : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (P : Fin m → Set (Fin n → ℝ)) (σ : Equiv.Perm (Fin m)) :
    subspaceMixedVolume W m (P ∘ σ) = subspaceMixedVolume W m P := by
  classical
  by_cases hm : Module.finrank ℝ W = m
  · obtain ⟨f⟩ := exists_orthonormalFrame W hm
    rw [subspaceMixedVolume_eq_of_frame f, subspaceMixedVolume_eq_of_frame f]
    exact multiMixedVolume_comp_equiv (fun k => f.coord '' P k) σ
  · unfold subspaceMixedVolume
    simp [hm]

theorem subspaceMixedVolume_add_singleton {n m : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (P : Fin m → Set (Fin n → ℝ)) (p : Fin m → Fin n → ℝ) :
    subspaceMixedVolume W m (fun k => P k + {p k}) = subspaceMixedVolume W m P := by
  classical
  by_cases hm : Module.finrank ℝ W = m
  · obtain ⟨f⟩ := exists_orthonormalFrame W hm
    rw [subspaceMixedVolume_eq_of_frame f, subspaceMixedVolume_eq_of_frame f]
    have himg : (fun k => f.coord '' (P k + {p k})) =
        fun k => f.coord '' P k + {f.coord (p k)} := by
      funext k
      simpa using image_smul_add_smul f.coord 1 1 (P k) {p k}
    rw [himg, multiMixedVolume_add_singleton]
  · unfold subspaceMixedVolume
    simp [hm]

theorem subspaceMixedVolume_nonneg {n m : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    {P : Fin m → Set (Fin n → ℝ)} (hP : ∀ k, IsPolytope (P k)) :
    0 ≤ subspaceMixedVolume W m P := by
  classical
  by_cases hm : Module.finrank ℝ W = m
  · obtain ⟨f⟩ := exists_orthonormalFrame W hm
    rw [subspaceMixedVolume_eq_of_frame f]
    exact multiMixedVolume_nonneg fun k => (hP k).image f.coord
  · unfold subspaceMixedVolume
    simp [hm]

theorem subspaceMixedVolume_const {n m : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (hm : Module.finrank ℝ W = m) {K : Set (Fin n → ℝ)} (hK : IsPolytope K) :
    subspaceMixedVolume W m (fun _ => K) = subspaceVolume W K := by
  obtain ⟨f⟩ := exists_orthonormalFrame W hm
  rw [subspaceMixedVolume_eq_of_frame f, subspaceVolume_eq_of_frame f]
  exact multiMixedVolume_const (hK.image f.coord)

theorem subspaceMixedVolume_cons_smul_add_smul {n m : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    {A B : Set (Fin n → ℝ)} {Q : Fin m → Set (Fin n → ℝ)}
    (hA : IsPolytope A) (hB : IsPolytope B) (hQ : ∀ k, IsPolytope (Q k))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    subspaceMixedVolume W (m + 1) (Fin.cons (a • A + b • B) Q) =
      a * subspaceMixedVolume W (m + 1) (Fin.cons A Q) +
        b * subspaceMixedVolume W (m + 1) (Fin.cons B Q) := by
  classical
  by_cases hm : Module.finrank ℝ W = m + 1
  · obtain ⟨f⟩ := exists_orthonormalFrame W hm
    rw [subspaceMixedVolume_eq_of_frame f, subspaceMixedVolume_eq_of_frame f,
      subspaceMixedVolume_eq_of_frame f]
    have h1 : (fun k => f.coord '' (Fin.cons (a • A + b • B) Q : Fin (m + 1) → Set (Fin n → ℝ)) k) =
        Fin.cons (a • (f.coord '' A) + b • (f.coord '' B)) (fun k => f.coord '' Q k) := by
      funext k
      refine Fin.cases ?_ (fun t => ?_) k
      · simpa using image_smul_add_smul f.coord a b A B
      · simp
    have h2 : (fun k => f.coord '' (Fin.cons A Q : Fin (m + 1) → Set (Fin n → ℝ)) k) =
        Fin.cons (f.coord '' A) (fun k => f.coord '' Q k) := by
      funext k; refine Fin.cases ?_ (fun t => ?_) k <;> simp
    have h3 : (fun k => f.coord '' (Fin.cons B Q : Fin (m + 1) → Set (Fin n → ℝ)) k) =
        Fin.cons (f.coord '' B) (fun k => f.coord '' Q k) := by
      funext k; refine Fin.cases ?_ (fun t => ?_) k <;> simp
    rw [h1, h2, h3]
    exact multiMixedVolume_cons_smul_add_smul (hA.image f.coord) (hB.image f.coord)
      (fun k => (hQ k).image f.coord) ha hb
  · unfold subspaceMixedVolume
    simp [hm]

/-- **Minkowski's theorem on an `m`-dimensional subspace `W`**: for polytopes `P_1, …, P_r ⊂ ℝⁿ`
and nonnegative scalars `λ_1, …, λ_r ≥ 0`,
`Vol_W(∑_k λ_k P_k) = ∑_{α : Fin m → Fin r} V_W(P_{α 1}, …, P_{α m}) ∏_t λ_{α t}`. -/
theorem subspaceVolume_finsetSum_smul_eq_subspaceMixedVolume {n m r : ℕ}
    (W : Submodule ℝ (Fin n → ℝ)) (hm : Module.finrank ℝ W = m)
    {P : Fin r → Set (Fin n → ℝ)} (hP : ∀ k, IsPolytope (P k))
    {lam : Fin r → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    subspaceVolume W (∑ k : Fin r, lam k • P k) =
      multiForm m r (fun α => subspaceMixedVolume W m (P ∘ α)) lam := by
  obtain ⟨f⟩ := exists_orthonormalFrame W hm
  rw [subspaceVolume_eq_of_frame f]
  have himg : f.coord '' (∑ k : Fin r, lam k • P k) =
      ∑ k : Fin r, lam k • (f.coord '' P k) := by
    rw [image_finsetSum_linear]
    refine Finset.sum_congr rfl fun k _ => ?_
    ext y
    simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, (map_smul f.coord (lam k) x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨lam k • x, ⟨x, hx, rfl⟩, map_smul f.coord (lam k) x⟩
  rw [himg, volume_finsetSum_smul_eq_multiMixedVolume (fun k => (hP k).image f.coord) hlam]
  have hnn : 0 ≤ multiForm m r (fun α => multiMixedVolume ((fun k => f.coord '' P k) ∘ α)) lam :=
    multiForm_nonneg (fun α => multiMixedVolume_nonneg fun t => (hP (α t)).image f.coord) hlam
  rw [ENNReal.toReal_ofReal hnn]
  unfold multiForm
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [subspaceMixedVolume_eq_of_frame f]
  rfl

/-- `pyramidConst (Pi.single 0 1) 0 = 1 / (m + 1)`: `pyramidMap (Pi.single 0 1) 0` is the
identity. -/
theorem pyramidConst_single_zero (m : ℕ) :
    pyramidConst (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) 0 = ((m + 1 : ℝ))⁻¹ := by
  have hid : pyramidMap (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) 0 = LinearMap.id := by
    refine LinearMap.ext fun x => funext fun i => ?_
    rw [pyramidMap_apply, LinearMap.id_apply]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simp; rfl
  rw [pyramidConst, hid, LinearMap.det_id, abs_one, mul_one]

/-- **Intrinsic pyramid volume for a unit normal**: if `u ∈ W` is a unit vector, `F` is compact
and lies in `{x | ⟨u, x⟩ = c}` with `c > 0`, and `W` has dimension `m + 1`, then
`Vol_W(pyramid F) = (c / (m + 1)) · Vol_{W ⊓ ker ⟨u, ·⟩}(F)`. -/
theorem subspaceVolume_pyramid_unit {n m : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (hm : Module.finrank ℝ W = m + 1) {u : Fin n → ℝ} (huW : u ∈ W) (hu1 : u ⬝ᵥ u = 1)
    {F : Set (Fin n → ℝ)} (hF : IsCompact F) {c : ℝ} (hc : 0 < c)
    (hFc : ∀ x ∈ F, u ⬝ᵥ x = c) :
    subspaceVolume W (pyramid F) =
      (c / (m + 1 : ℝ)) *
        subspaceVolume (W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u)) F := by
  have hu0 : u ≠ 0 := fun h => by rw [h, dotProduct_zero] at hu1; norm_num at hu1
  have hm' : Module.finrank ℝ
      (W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u) : Submodule ℝ (Fin n → ℝ)) = m := by
    rw [finrank_inf_ker_dotProduct W huW hu0, hm]
    simp
  obtain ⟨f'⟩ := exists_orthonormalFrame _ hm'
  set f := f'.cons huW hu1 with hf_def
  rw [subspaceVolume_eq_of_frame f, subspaceVolume_eq_of_frame f']
  have hpyr : f.coord '' pyramid F = pyramid (f.coord '' F) := by
    ext y
    simp only [Set.mem_image, pyramid]
    constructor
    · rintro ⟨_, ⟨t, ht, x, hx, rfl⟩, rfl⟩
      exact ⟨t, ht, f.coord x, ⟨x, hx, rfl⟩, (map_smul f.coord t x).symm⟩
    · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨t • x, ⟨t, ht, x, hx, rfl⟩, map_smul f.coord t x⟩
  have hFimg : IsCompact (f.coord '' F) := hF.image f.coord.continuous_of_finiteDimensional
  have hFc' : ∀ y ∈ f.coord '' F, (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) ⬝ᵥ y = c := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← f'.coord_cons_self huW hu1, f.dot_coord huW x]
    exact hFc x hx
  have hrem : Fin.removeNth 0 '' (f.coord '' F) = f'.coord '' F := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, f'.removeNth_zero_coord_cons huW hu1 x⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f.coord x, ⟨x, hx, rfl⟩, (f'.removeNth_zero_coord_cons huW hu1 x).symm⟩
  have h1 : (Pi.single (0 : Fin (m + 1)) (1 : ℝ) : Fin (m + 1) → ℝ) 0 ≠ 0 := by simp
  rw [hpyr, volume_pyramid h1 hFimg hc hFc', pyramidConst_single_zero, hrem,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

end SubspaceMeasure

end PosetSharedMiddle
