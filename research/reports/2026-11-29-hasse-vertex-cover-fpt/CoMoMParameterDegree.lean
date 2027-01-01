import CoMoMGenericMinors
import ExactPerturbation

open scoped Polynomial BigOperators
set_option linter.unusedSectionVars false

namespace CoMoMParameterDegree

open CoMoMGenericMinors CoMoMIndexAdapter

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A determinant term uses exactly one entry from each column. -/
theorem detDegree {s : Type*} [Fintype s] [DecidableEq s]
    (A : Matrix s s ℚ[X]) (w : s → ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ w j) :
    A.det.natDegree ≤ ∑ i, w i := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => h (σ i) i

theorem rawDegree (D B : κ → ι → ℚ) (T : Finset ι) (I : MinorI κ T.card) :
    (rawPoly D B T I).natDegree ≤ T.card := by
  unfold rawPoly
  have hd := detDegree (s := Fin T.card)
    (Matrix.of (fun r c => pencilEntry
      (ConcreteStarForms.starMinor Finset.univ (localCoefficients D T) I r c)
      (ConcreteStarForms.starMinor Finset.univ (localCoefficients B T) I r c)))
    (fun _ => 1) (fun i j => pencilEntry_degree _ _)
  simpa using hd

theorem augDegree (D B : κ → ι → ℚ) (T : Finset ι) (I : MinorI κ T.card) (k : κ) :
    (augPoly D B T I k).natDegree ≤ T.card := by
  unfold augPoly
  have hd := detDegree (Matrix.of (fun r : Fin (T.card+1) =>
      Fin.snoc (fun c => pencilEntry
        (ConcreteStarForms.stackedAug
          (ConcreteStarForms.starMinor Finset.univ (localCoefficients D T) I)
          (localCoefficients D T k) r c.castSucc)
        (ConcreteStarForms.stackedAug
          (ConcreteStarForms.starMinor Finset.univ (localCoefficients B T) I)
          (localCoefficients B T k) r c.castSucc)) 1))
      (Fin.snoc (fun _ : Fin T.card => 1) 0) (by
        intro i j
        refine Fin.lastCases ?_ (fun c => ?_) j
        · simp
        · simpa using pencilEntry_degree _ _)
  simpa [Fin.sum_univ_castSucc] using hd

def degreeBound (R M : ℕ) : ℕ := 2^R * 2^M * ((M+1)*M)

theorem minorProduct_degree (D B : κ → ι → ℚ) :
    (minorProduct D B).natDegree ≤ degreeBound (Fintype.card ι) (Fintype.card κ) := by
  classical
  let M := Fintype.card κ
  have each (T : Finset ι) (I : MinorI κ T.card) :
      (rawPoly D B T I * ∏ k ∈ (Finset.univ \ I.val), augPoly D B T I k).natDegree
        ≤ (M+1)*M := by
    have hT : T.card ≤ M := by
      rw [← (Finset.mem_powersetCard.mp I.prop).2]
      exact Finset.card_le_univ _
    have hc : (Finset.univ \ I.val).card ≤ M := Finset.card_le_univ _
    refine Polynomial.natDegree_mul_le.trans ?_
    refine Nat.le_trans (Nat.add_le_add (rawDegree D B T I) (Polynomial.natDegree_prod_le _ _)) ?_
    have hs : (∑ k ∈ (Finset.univ \ I.val), (augPoly D B T I k).natDegree) ≤
        (Finset.univ \ I.val).card * T.card := by
      calc
        _ ≤ ∑ k ∈ (Finset.univ \ I.val), T.card :=
          Finset.sum_le_sum (fun k _ => augDegree D B T I k)
        _ = _ := by simp
    have hm := Nat.mul_le_mul hc hT
    rw [Nat.add_mul, one_mul]
    omega
  have hcnt (T : Finset ι) : Fintype.card (MinorI κ T.card) ≤ 2^M := by
    rw [Fintype.card_coe]
    calc
      _ ≤ ((Finset.univ : Finset κ).powerset).card :=
        Finset.card_le_card (fun J hj => Finset.mem_powerset.mpr
          (Finset.mem_powersetCard.mp hj).1)
      _ = 2^M := by simp [M]
  have hinner (T : Finset ι) :
      (∏ I : MinorI κ T.card,
        rawPoly D B T I * ∏ k ∈ (Finset.univ \ I.val), augPoly D B T I k).natDegree ≤
        2^M * ((M+1)*M) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : MinorI κ T.card, (M+1)*M := Finset.sum_le_sum fun I _ => each T I
      _ = Fintype.card (MinorI κ T.card) * ((M+1)*M) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hcnt T)
  unfold minorProduct
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Finset ι, 2^M * ((M+1)*M) := Finset.sum_le_sum fun T _ => hinner T
    _ = degreeBound (Fintype.card ι) (Fintype.card κ) := by
      simp [M, degreeBound, Fintype.card_finset, Nat.mul_assoc]

theorem gridMono {a b : ℕ} (h : a ≤ b) :
    ExactPerturbation.grid a ⊆ ExactPerturbation.grid b := by
  unfold ExactPerturbation.grid
  exact Finset.image_subset_image (Finset.range_mono h)

noncomputable def goodSamples (D B : κ → ι → ℚ) (N : ℕ) : Finset ℚ := by
  classical
  exact (ExactPerturbation.grid
    (N+1+degreeBound (Fintype.card ι) (Fintype.card κ))).filter
      (fun t => (minorProduct D B).eval t ≠ 0)

theorem enoughActualGood (D B : κ → ι → ℚ) (N : ℕ)
    (h : ∀ T, LocalMinors B T) : N+1 ≤ (goodSamples D B N).card := by
  classical
  have hs := ExactPerturbation.enough_good _ (minorProduct_nonzero D B h) N
  refine hs.trans (Finset.card_le_card ?_)
  unfold goodSamples
  exact Finset.filter_subset_filter _ (gridMono
    (Nat.add_le_add_left (minorProduct_degree D B) (N+1)))

theorem goodSample_properties (D B : κ → ι → ℚ) (N : ℕ) (t : ℚ)
    (ht : t ∈ goodSamples D B N) :
    0 < t ∧ ∀ T, LocalMinors (perturb D B t) T := by
  classical
  unfold goodSamples at ht
  have hm := Finset.mem_filter.mp ht
  exact ⟨ExactPerturbation.grid_pos hm.1, (minorProduct_eval_iff D B t).mp hm.2⟩

/-- The actual minor-pencil product supports exact interpolation with
only a parameter-only additive overhead in the positive integer grid. -/
theorem interpolateActualGood (D B : κ → ι → ℚ) (N : ℕ)
    (h : ∀ T, LocalMinors B T) (p : ℚ[X]) (hp : p.natDegree ≤ N) :
    Lagrange.interpolate (goodSamples D B N) id (fun t => p.eval t) = p :=
  ExactPerturbation.lagrange_recovers p _ N hp (enoughActualGood D B N h)

end CoMoMParameterDegree

#print axioms CoMoMParameterDegree.minorProduct_degree

#print axioms CoMoMParameterDegree.enoughActualGood
#print axioms CoMoMParameterDegree.goodSample_properties
#print axioms CoMoMParameterDegree.interpolateActualGood
