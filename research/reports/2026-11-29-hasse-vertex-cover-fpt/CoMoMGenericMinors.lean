import CoMoMIndexAdapter
import GeneralizedVandermonde

namespace CoMoMGenericMinors

set_option linter.unusedSectionVars false
open scoped Polynomial BigOperators

open CoMoMIndexAdapter ConcreteStarForms

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem lastCasesInjective {A : Type*} {s : ℕ} (f : Fin s → A) (z : A)
    (hf : Function.Injective f) (hz : ∀ i, f i ≠ z) :
    Function.Injective (Fin.lastCases z f) := by
  intro a b
  refine Fin.lastCases ?_ (fun i => ?_) a
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · intro _; rfl
    · intro h
      exact False.elim (hz j (by simpa using h.symm))
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · intro h
      exact False.elim (hz i (by simpa using h))
    · intro h
      have he : f i = f j := by simpa using h
      rw [hf he]

/-- Positive distinct nodes and positive distinct powers yield all of the
actual local determinants required by the concrete CoMoM square systems. -/
theorem powerLocalMinors (x : κ → ℚ) (d : ι → ℕ)
    (hx : Function.Injective x) (hd : Function.Injective d)
    (px : ∀ k, 0 < x k) (pd : ∀ i, d i ≠ 0) (T : Finset ι) :
    LocalMinors (fun k i => x k ^ d i) T := by
  classical
  let E : Fin T.card → ℕ := fun r => d ((localOrder T).symm r : ι)
  have hE : Function.Injective E := by
    intro a b h
    apply (localOrder T).symm.injective
    apply Subtype.ext
    exact hd h
  have hEpos : ∀ i, E i ≠ 0 := fun i => pd _
  constructor
  · intro I
    let eI := (Finset.equivFinOfCardEq
      (Finset.mem_powersetCard.mp I.prop).2).symm
    let y : Fin T.card → ℚ := fun r => x ((eI r).val)
    have hy : Function.Injective y := by
      intro a b h
      exact eI.injective (Subtype.ext (hx h))
    exact GeneralizedVandermonde.positive_generalized_vandermonde y E hy hE (fun i => px _)
  · intro I k hk
    let eI := (Finset.equivFinOfCardEq
      (Finset.mem_powersetCard.mp I.prop).2).symm
    let y : Fin T.card → ℚ := fun r => x ((eI r).val)
    have hy : Function.Injective y := by
      intro a b h
      exact eI.injective (Subtype.ext (hx h))
    have hkn : k ∉ I.val := (Finset.mem_sdiff.mp hk).2
    have hyn : ∀ i, y i ≠ x k := by
      intro i hi
      exact hkn (hx hi ▸ (eI i).property)
    let yy : Fin (T.card+1) → ℚ := Fin.lastCases (x k) y
    let ee : Fin (T.card+1) → ℕ := Fin.lastCases 0 E
    have hyy : Function.Injective yy := lastCasesInjective y (x k) hy hyn
    have hee : Function.Injective ee := lastCasesInjective E 0 hE hEpos
    have hpos : ∀ i, 0 < yy i := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [yy] using px k
      · simpa [yy, y] using px ((eI j).val)
    have hV := GeneralizedVandermonde.positive_generalized_vandermonde yy ee hyy hee hpos
    have heq : stackedAug (starMinor (Finset.univ : Finset κ)
        (localCoefficients (fun k i => x k ^ d i) T) I)
        (localCoefficients (fun k i => x k ^ d i) T k) =
        Matrix.of (fun r c => yy r ^ ee c) := by
      ext r c
      refine Fin.lastCases ?_ (fun i => ?_) r
      · refine Fin.lastCases ?_ (fun j => ?_) c <;>
          simp [stackedAug, yy, ee, E, localCoefficients]
      · refine Fin.lastCases ?_ (fun j => ?_) c <;>
          simp [stackedAug, yy, ee, E, y, eI, starMinor, localCoefficients]
    rwa [heq]

/-- Explicit positive integer generalized Vandermonde station matrix. -/
def integerMatrix (x : κ → ℕ) (d : ι → ℕ) (k : κ) (i : ι) : ℚ :=
  (((x k + 1) ^ (d i + 1) : ℕ) : ℚ)

theorem integerLocalMinors (x : κ → ℕ) (d : ι → ℕ)
    (hx : Function.Injective x) (hd : Function.Injective d)
    (T : Finset ι) : LocalMinors (integerMatrix x d) T := by
  have eq : integerMatrix x d =
      fun k i => ((x k : ℚ) + 1) ^ (d i + 1) := by
    funext k i
    simp [integerMatrix]
  rw [eq]
  apply powerLocalMinors
  · intro k l h
    apply hx
    exact_mod_cast add_right_cancel h
  · intro i j h
    exact hd (Nat.add_right_cancel h)
  · intro k
    positivity
  · intro i
    omega

noncomputable def pencilEntry (a b : ℚ) : ℚ[X] := Polynomial.C b * Polynomial.X + Polynomial.C a

theorem pencilEntry_degree (a b : ℚ) : (pencilEntry a b).natDegree ≤ 1 :=
  Polynomial.natDegree_linear_le

@[simp] theorem pencilEntry_coeff_one (a b : ℚ) :
    (pencilEntry a b).coeff 1 = b := by
  simp [pencilEntry]

theorem detPencilCoeff {s : Type*} [Fintype s] [DecidableEq s]
    (A B : Matrix s s ℚ) :
    (Matrix.of (fun i j => pencilEntry (A i j) (B i j))).det.coeff (Fintype.card s) =
      B.det := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Polynomial.coeff_smul]
  congr 1
  simpa only [Finset.card_univ, Nat.mul_one, pencilEntry_coeff_one, Matrix.of_apply] using
    Polynomial.coeff_prod_of_natDegree_le
      (s := Finset.univ) (fun i => pencilEntry (A (σ i) i) (B (σ i) i)) 1
      (fun i _ => pencilEntry_degree _ _)

theorem detPencilAugCoeff {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℚ) (a b : Fin n → ℚ) :
    (Matrix.of (fun r : Fin (n+1) =>
      Fin.snoc (fun j => pencilEntry (Fin.lastCases a (fun i => A i) r j)
        (Fin.lastCases b (fun i => B i) r j)) 1)).det.coeff n = (stackedAug B b).det := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Polynomial.coeff_smul]
  congr 1
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Matrix.of_apply, stackedAug, Fin.snoc_last, Fin.snoc_castSucc, mul_one]
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.mul_one, pencilEntry_coeff_one] using
    Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ)
      (fun i : Fin n => pencilEntry
         (Fin.lastCases a (fun r => A r) (σ i.castSucc) i)
         (Fin.lastCases b (fun r => B r) (σ i.castSucc) i)) 1
      (fun i _ => pencilEntry_degree _ _)

abbrev MinorI (κ : Type*) [Fintype κ] [DecidableEq κ] (n : ℕ) :=
  ↥((Finset.univ : Finset κ).powersetCard n)

noncomputable def rawPoly (D B : κ → ι → ℚ) (T : Finset ι) (I : MinorI κ T.card) :
    ℚ[X] :=
  (Matrix.of (fun r c => pencilEntry
    (starMinor Finset.univ (localCoefficients D T) I r c)
    (starMinor Finset.univ (localCoefficients B T) I r c))).det

noncomputable def augPoly (D B : κ → ι → ℚ) (T : Finset ι)
    (I : MinorI κ T.card) (k : κ) : ℚ[X] :=
  (Matrix.of (fun r : Fin (T.card+1) =>
    Fin.snoc (fun c => pencilEntry
      (stackedAug (starMinor Finset.univ (localCoefficients D T) I) (localCoefficients D T k)
        r c.castSucc)
      (stackedAug (starMinor Finset.univ (localCoefficients B T) I) (localCoefficients B T k)
        r c.castSucc)) 1)).det

theorem rawPoly_nonzero (D B : κ → ι → ℚ) (T : Finset ι)
    (I : MinorI κ T.card) (h : LocalMinors B T) : rawPoly D B T I ≠ 0 := by
  intro hz
  have he := detPencilCoeff (starMinor Finset.univ (localCoefficients D T) I)
    (starMinor Finset.univ (localCoefficients B T) I)
  change (rawPoly D B T I).coeff (Fintype.card (Fin T.card)) = _ at he
  rw [hz, Polynomial.coeff_zero] at he
  exact h.1 I he.symm

theorem augPoly_nonzero (D B : κ → ι → ℚ) (T : Finset ι)
    (I : MinorI κ T.card) (k : κ) (hk : k ∈ Finset.univ \ I.val)
    (h : LocalMinors B T) : augPoly D B T I k ≠ 0 := by
  intro hz
  have he := detPencilAugCoeff (starMinor Finset.univ (localCoefficients D T) I)
    (starMinor Finset.univ (localCoefficients B T) I)
    (localCoefficients D T k) (localCoefficients B T k)
  simp only [augPoly, stackedAug, Fin.snoc_castSucc] at hz
  rw [hz, Polynomial.coeff_zero] at he
  exact h.2 I k hk he.symm

def perturb (D B : κ → ι → ℚ) (t : ℚ) (k : κ) (i : ι) : ℚ :=
  D k i + t * B k i

theorem rawPoly_eval (D B : κ → ι → ℚ) (T : Finset ι)
    (I : MinorI κ T.card) (t : ℚ) :
    (rawPoly D B T I).eval t =
      (starMinor Finset.univ (localCoefficients (perturb D B t) T) I).det := by
  rw [rawPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext r c
  simp [pencilEntry, starMinor, localCoefficients, perturb]
  ring

theorem augPoly_eval (D B : κ → ι → ℚ) (T : Finset ι)
    (I : MinorI κ T.card) (k : κ) (t : ℚ) :
    (augPoly D B T I k).eval t =
      (stackedAug (starMinor Finset.univ (localCoefficients (perturb D B t) T) I)
        (localCoefficients (perturb D B t) T k)).det := by
  rw [augPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext r c
  refine Fin.lastCases ?_ (fun j => ?_) c
  · simp [stackedAug]
  · refine Fin.lastCases ?_ (fun i => ?_) r <;>
      simp [stackedAug, pencilEntry, starMinor, localCoefficients, perturb] <;> ring

/-- Single exceptional polynomial for all actual local minors. -/
noncomputable def minorProduct (D B : κ → ι → ℚ) : ℚ[X] :=
  ∏ T : Finset ι, ∏ I : MinorI κ T.card,
    rawPoly D B T I * ∏ k ∈ (Finset.univ \ I.val), augPoly D B T I k

theorem minorProduct_nonzero (D B : κ → ι → ℚ)
    (h : ∀ T, LocalMinors B T) : minorProduct D B ≠ 0 := by
  unfold minorProduct
  refine Finset.prod_ne_zero_iff.mpr (fun T _ => ?_)
  refine Finset.prod_ne_zero_iff.mpr (fun I _ => ?_)
  refine mul_ne_zero (rawPoly_nonzero D B T I (h T)) ?_
  exact Finset.prod_ne_zero_iff.mpr (fun k hk => augPoly_nonzero D B T I k hk (h T))

theorem minorProduct_eval_iff (D B : κ → ι → ℚ) (t : ℚ) :
    (minorProduct D B).eval t ≠ 0 ↔ ∀ T, LocalMinors (perturb D B t) T := by
  simp only [minorProduct, Polynomial.eval_prod, Polynomial.eval_mul,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, mul_ne_zero_iff,
    rawPoly_eval, augPoly_eval]
  constructor
  · intro h T
    exact ⟨fun I => (h T I).1, fun I k hk => (h T I).2 k hk⟩
  · intro h T I
    exact ⟨(h T).1 I, (h T).2 I⟩

/-- All exceptional perturbation values are roots of one nonzero polynomial
whose factors are exactly the square and augmented minor pencils. -/
theorem integerPerturbationNonzero
    (D : κ → ι → ℚ) (x : κ → ℕ) (d : ι → ℕ)
    (hx : Function.Injective x) (hd : Function.Injective d) :
    minorProduct D (integerMatrix x d) ≠ 0 :=
  minorProduct_nonzero D _ (integerLocalMinors x d hx hd)

theorem exists_small_positive_nonroot (P : ℚ[X]) (hP : P ≠ 0) :
    ∃ t : ℕ, 0 < t ∧ t ≤ P.natDegree + 1 ∧ P.eval (t : ℚ) ≠ 0 := by
  classical
  by_contra h
  let s := Finset.range (P.natDegree+1)
  let f : ℕ → ℚ := fun t => ((t+1 : ℕ) : ℚ)
  have inj : Function.Injective f := by
    intro a b hab
    change ((a+1 : ℕ) : ℚ) = ((b+1 : ℕ) : ℚ) at hab
    have he : a+1 = b+1 := by exact_mod_cast hab
    omega
  have hsub : s.image f ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    have hlt : t < P.natDegree+1 := Finset.mem_range.mp ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    by_contra hz
    exact h ⟨t+1, by omega, by omega, hz⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ inj] at hc
  have hc' : s.card = P.natDegree+1 := Finset.card_range _
  have hd := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  omega

theorem exists_integer_perturbation
    (D : κ → ι → ℚ) (x : κ → ℕ) (d : ι → ℕ)
    (hx : Function.Injective x) (hd : Function.Injective d) :
    ∃ t : ℕ, 0 < t ∧ t ≤ (minorProduct D (integerMatrix x d)).natDegree + 1 ∧
      ∀ T, LocalMinors (perturb D (integerMatrix x d) (t : ℚ)) T := by
  obtain ⟨t, ht, ht', hn⟩ := exists_small_positive_nonroot _
    (integerPerturbationNonzero D x d hx hd)
  exact ⟨t, ht, ht', (minorProduct_eval_iff _ _ _).mp hn⟩

end CoMoMGenericMinors

#print axioms CoMoMGenericMinors.powerLocalMinors
#print axioms CoMoMGenericMinors.integerLocalMinors

#print axioms CoMoMGenericMinors.detPencilCoeff
#print axioms CoMoMGenericMinors.detPencilAugCoeff

#print axioms CoMoMGenericMinors.rawPoly_eval
#print axioms CoMoMGenericMinors.augPoly_eval

#print axioms CoMoMGenericMinors.minorProduct_nonzero
#print axioms CoMoMGenericMinors.minorProduct_eval_iff
#print axioms CoMoMGenericMinors.integerPerturbationNonzero

#print axioms CoMoMGenericMinors.exists_integer_perturbation
