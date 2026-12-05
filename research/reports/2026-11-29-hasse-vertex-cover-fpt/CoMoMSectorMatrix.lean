import CoMoMDuality
import CoMoMContraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open scoped BigOperators
set_option linter.unusedSectionVars false

namespace CoMoMSectorMatrix

open CoMoMDuality CoMoMContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def layer (T : Finset ι) (j : ℕ) : Finset (ι → ℕ) :=
  (Finset.piAntidiag Finset.univ j).filter (fun k => supp k ⊆ T)

theorem memLayer (T : Finset ι) (j : ℕ) (k : ι → ℕ) :
    k ∈ layer T j ↔ deg k = j ∧ supp k ⊆ T := by
  simp [layer, Finset.mem_piAntidiag, deg]

theorem suppMono {a b : ι → ℕ} (h : a ≤ b) : supp a ⊆ supp b := by
  intro i hi
  simp [supp] at hi ⊢
  have hh : a i ≤ b i := h i
  omega

theorem le_addBase (a k : ι → ℕ) : a ≤ a + k := fun _ => Nat.le_add_right _ _

theorem add_subBase (a k : ι → ℕ) : a+k-a = k := by
  ext r
  change a r+k r-a r = k r
  omega

theorem sub_addBase {a b : ι → ℕ} (h : a ≤ b) : a+(b-a) = b := by
  ext r
  change a r+(b r-a r) = b r
  have hh : a r ≤ b r := h r
  omega

theorem reindexedRestriction (D : ι → ℚ) (T : Finset ι)
    (a : ι → ℕ) (ha : supp a ⊆ T) (j : ℕ) (f : State ι) :
    (∑ k ∈ layer T j, (Nat.multinomial Finset.univ k : ℚ) *
          (∏ i, D i ^ k i) * f (a+k)) =
      ∑ b ∈ layer T (deg a+j), restrictCoeff D a j b * f b := by
  classical
  have hfilter :
      (∑ b ∈ (layer T (deg a + j)).filter (fun b => a ≤ b),
          restrictCoeff D a j b * f b) =
      ∑ b ∈ layer T (deg a + j), restrictCoeff D a j b * f b := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h : a ≤ b <;> simp [restrictCoeff, h]
  rw [← hfilter]
  apply Finset.sum_bij (fun (k : ι → ℕ) _ => a+k)
  · intro k hk
    have hm := (memLayer _ _ _).mp hk
    simp only [Finset.mem_filter, memLayer, deg_add, hm.1, supp_add, le_addBase, and_true]
    exact ⟨trivial, Finset.union_subset ha hm.2⟩
  · intro k hk l hl eq
    exact add_left_cancel eq
  · intro b hb
    have h := (Finset.mem_filter.mp hb).2
    have hval := sub_addBase h
    have hdeg := congrArg deg hval
    rw [deg_add, ((memLayer _ _ _).mp (Finset.mem_filter.mp hb).1).1] at hdeg
    have hs := ((memLayer _ _ _).mp (Finset.mem_filter.mp hb).1).2
    refine ⟨b-a, (memLayer _ _ _).mpr ⟨Nat.add_left_cancel hdeg, ?_⟩, hval⟩
    apply Finset.Subset.trans _ hs
    apply suppMono
    intro r
    exact Nat.sub_le _ _
  · intro k hk
    have hm := (memLayer _ _ _).mp hk
    have hh := add_subBase a k
    have hp : (fun i => (a+k) i - a i) = k := hh
    have gd : (∑ i, k i) = j := hm.1
    simp [restrictCoeff, gd]

def ones (T : Finset ι) : ι → ℕ := fun i => if i ∈ T then 1 else 0

theorem degOnes (T : Finset ι) : deg (ones T) = T.card := by
  simp [deg, ones]

theorem onesLe (a : ι → ℕ) : ones (supp a) ≤ a := by
  intro i
  change (if i ∈ supp a then 1 else 0) ≤ a i
  by_cases h : a i = 0
  · simp [supp, h]
  · have hm : i ∈ supp a := by simp [supp, h]
    rw [ite_eq_left hm]
    omega

/-- The support-sector population equation written as a restriction-matrix row. -/
theorem sectorRestriction {κ : Type*} [Fintype κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (f : κ → State ι) (M : ℕ)
    (ce : ∀ k a, deg a < M → f k a = ∑ r, D k r * f k (a + e r))
    (pc : ∀ a r, deg a < M → (∑ k, m k * D k r * f k (a + e r)) = 0)
    (γ : ι → ℕ) (j : ℕ) (h : deg γ + j = M)
    (vanish : ∀ k b, deg b = M → supp γ ⊂ supp b → f k b = 0)
    (r : ι) (hr : r ∈ supp γ) :
    let T := supp γ
    let a := γ - ones T
    (∑ k, m k * D k r *
      (∑ b ∈ layer T (M-T.card), restrictCoeff (D k) a j b * f k (ones T + b))) = 0 := by
  dsimp only
  let T := supp γ
  let v := ones T
  let a := γ - v
  have heq : v+a = γ := sub_addBase (onesLe γ)
  have hdeg : deg a+j = M-T.card := by
    have hh := congrArg deg heq
    change deg (ones T+a) = deg γ at hh
    rw [deg_add, degOnes] at hh
    omega
  have ha : supp a ⊆ T := by
    apply suppMono
    intro i
    exact Nat.sub_le _ _
  have hp := sectorPopulation D m f M ce pc γ j h vanish r hr
  change (∑ k, m k * D k r *
    (∑ b ∈ layer T (M-T.card), restrictCoeff (D k) a j b * f k (v+b))) = 0
  calc
    _ = ∑ k, m k * D k r *
      (∑ b ∈ layer T j, (Nat.multinomial Finset.univ b : ℚ) *
        (∏ i, D k i ^ b i) * f k (γ+b)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← hdeg, ← reindexedRestriction (D k) T a ha j (fun b => f k (v+b))]
      congr 1
      apply Finset.sum_congr rfl
      intro b hb
      rw [← add_assoc, heq]
    _ = 0 := hp

theorem weightNonzero (a : ι → ℕ) : (weight a : ℚ) ≠ 0 := by
  exact_mod_cast (Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _) :
    (∏ i, (a i).factorial) ≠ 0)

/-- Factorial basis rescaling converts restriction entries back to coefficients
of the original shift polynomial. -/
theorem shiftScaled (D : ι → ℚ) (a b : ι → ℕ) (j : ℕ) (z : ℚ) :
    shiftCoeff D b a j * (z / (weight b : ℚ)) =
      (restrictCoeff D a j b * z) / ((weight a : ℚ) * (j.factorial : ℚ)) := by
  have h := scalarAdjoint D b a j
  have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [weightNonzero a, weightNonzero b, hj]
  linear_combination z*h

theorem sectorShift {κ : Type*} [Fintype κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (f : κ → State ι) (M : ℕ)
    (ce : ∀ k a, deg a < M → f k a = ∑ r, D k r * f k (a + e r))
    (pc : ∀ a r, deg a < M → (∑ k, m k * D k r * f k (a + e r)) = 0)
    (γ : ι → ℕ) (j : ℕ) (h : deg γ + j = M)
    (vanish : ∀ k b, deg b = M → supp γ ⊂ supp b → f k b = 0)
    (r : ι) (hr : r ∈ supp γ) :
    let T := supp γ
    let a := γ - ones T
    (∑ k, m k * D k r *
      (∑ b ∈ layer T (M-T.card),
        shiftCoeff (D k) b a j * (f k (ones T+b) / (weight b : ℚ)))) = 0 := by
  dsimp only
  have hp := sectorRestriction D m f M ce pc γ j h vanish r hr
  dsimp only at hp
  simp_rw [shiftScaled, div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
  rw [← Finset.sum_mul, hp, zero_mul]

/-- Every row in a support-sector shift matrix follows from the original moment
relations, not just rows already presented as a decremented full-support state. -/
theorem anySectorShiftRow {κ : Type*} [Fintype κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (f : κ → State ι) (M : ℕ)
    (ce : ∀ k a, deg a < M → f k a = ∑ r, D k r * f k (a + e r))
    (pc : ∀ a r, deg a < M → (∑ k, m k * D k r * f k (a + e r)) = 0)
    (T : Finset ι) (hT : T.card ≤ M)
    (a : ι → ℕ) (ha : supp a ⊆ T) (j : ℕ) (h : deg a + j = M-T.card)
    (vanish : ∀ k b, deg b = M → T ⊂ supp b → f k b = 0)
    (r : ι) (hr : r ∈ T) :
    (∑ k, m k * D k r *
      (∑ b ∈ layer T (M-T.card),
        shiftCoeff (D k) b a j * (f k (ones T+b) / (weight b : ℚ)))) = 0 := by
  have hOnes : supp (ones T) = T := by
    ext i
    by_cases hi : i ∈ T <;> simp [supp, ones, hi]
  have hs : supp (ones T+a) = T := by
    rw [supp_add, hOnes, Finset.union_eq_left.mpr ha]
  have hd : deg (ones T+a) + j = M := by
    rw [deg_add, degOnes]
    omega
  have hv : ∀ k b, deg b = M → supp (ones T+a) ⊂ supp b → f k b = 0 := by
    simpa [hs] using vanish
  have hr' : r ∈ supp (ones T+a) := by simpa [hs] using hr
  have hh := sectorShift D m f M ce pc (ones T+a) j hd hv r hr'
  dsimp only at hh
  simpa only [hs, add_subBase] using hh

end CoMoMSectorMatrix

#print axioms CoMoMSectorMatrix.reindexedRestriction

#print axioms CoMoMSectorMatrix.sectorRestriction
#print axioms CoMoMSectorMatrix.shiftScaled

#print axioms CoMoMSectorMatrix.sectorShift

#print axioms CoMoMSectorMatrix.anySectorShiftRow
