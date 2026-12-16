import HasseMagnitude
import HasseCost

/-! Integer perturbations bound the matrix entries uniformly on
the whole grid. This includes all inactive submatrices. -/
namespace HasseCounting
open CoMoMActualStep CoMoMRecursiveEvaluator CoMoMRecursiveGeneric
open CoMoMGenericMinors CoMoMParameterDegree CoMoMCoefficientGrowth

variable {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}

def entrySize (R M n : ℕ) := 1+gridSize R M n*(M+1)^R

theorem sample_entries {R M : ℕ} (hr : r ≤ R) (hm : Fintype.card K ≤ M)
    (a : K → Alphabet r → Bool) (n : ℕ) (t : ℚ)
    (ht : t ∈ recursiveGoodSamples r (matrix a) (integerMatrix (serial K)
      (serial (Alphabet r))) n) :
    Entries (perturb (matrix a) (integerMatrix (serial K) (serial (Alphabet r))) t)
      (entrySize R M n) := by
  intro i j
  have hx : serial K i + 1 ≤ M := (Fintype.equivFin K i).isLt.trans_le hm
  have hd : serial (Alphabet r) j + 1 ≤ R :=
    Nat.le_trans ((Fintype.equivFin (Alphabet r) j).isLt) ((cardAlphabet r).le.trans hr)
  have b : Small (integerMatrix (serial K) (serial (Alphabet r)) i j) ((M+1)^R) :=
    ⟨_,(Nat.pow_le_pow_left (show serial K i + 1 ≤ M+1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) hd),rfl⟩
  have u : Small (matrix a i j) 1 := by
    unfold matrix GapWordCoefficients.row
    split
    · exact ⟨1,le_rfl,Nat.cast_one.symm⟩
    · exact ⟨0,by decide,Nat.cast_zero.symm⟩
  have h : Small t (gridSize R M n) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    refine ⟨x+1,?_,by simp⟩
    have z : x+1 ≤ gridSize r (Fintype.card K) n := Finset.mem_range.mp hx
    refine z.trans ?_
    unfold gridSize degreeBound
    gcongr
  exact u.add (h.mul b)

omit [Fintype K] [DecidableEq K] in
theorem inactive_entries {J : Type} {B : ℕ} {D : K → Coord J → ℚ} (h : Entries D B) :
    Entries (inactiveD D) B := fun k j => h k (Sum.inl j)

theorem within_degree {J : Type} [Fintype J] {p : J →₀ ℤ} {n : ℕ} (h : Within p n) :
    populationDegree (natPop p) ≤ Fintype.card J*n := by
  calc
    _ ≤ ∑ _j : J, n := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

def bitBudget (R M n : ℕ) :=
  (1+R*entrySize R M n)*(M+R+1+R*n)+1

theorem normalized_size {R M n : ℕ} (hr : r ≤ R)
    {D : K → Alphabet r → ℚ} (h : Entries D (entrySize R M n))
    (m : K → ℕ) (p : Alphabet r →₀ ℤ) (hm : (∑ i, m i) ≤ M+R+1) (hp : Within p n) :
    ∃ x : ℕ, x < 2^bitBudget R M n ∧ VertexCoverMoments.signedG D m p = x := by
  have hc := (cardAlphabet r).le.trans hr
  have hd := (within_degree hp).trans (Nat.mul_le_mul_right n hc)
  obtain ⟨x,hx,e⟩ := signed_small h m p _ (Nat.add_le_add hm hd)
  refine ⟨x,hx.trans_lt (Nat.pow_lt_pow_right (by decide) ?_),e⟩
  unfold bitBudget
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _))

end HasseCounting
