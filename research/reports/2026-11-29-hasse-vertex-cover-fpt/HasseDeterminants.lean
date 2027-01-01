import HasseFractions

/-! Determinant expansion and the two values needed for an exact
Cramer quotient. The factorial in the expansion is bounded using
the order of the matrix alone. -/
namespace HasseCounting

def detBudget (w b : ℕ) := w^w * (w*b+1)

variable {U : Type} [Fintype U] [DecidableEq U] {w b : ℕ}

theorem det_size (A : Matrix U U ℚ) (sz : Fintype.card U ≤ w)
    (e : ∀ i j, Fraction (A i j) b) : Fraction A.det (detBudget w b) := by
  rw [Matrix.det_apply]
  have h (σ : Equiv.Perm U) (_ : σ ∈ Finset.univ) :
      Fraction (Equiv.Perm.sign σ • ∏ i, A (σ i) i) (w*b) := by
    have q := (Fraction.prod Finset.univ (fun i => A (σ i) i) (fun i _ => e _ _)).mono
      (Nat.mul_le_mul_right _ (Finset.card_univ.le.trans sz))
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with g | g
    · simpa [g] using q
    · simpa [g,Units.smul_def] using q.neg
  refine (Fraction.sum _ _ h).mono (Nat.mul_le_mul_right _ ?_)
  rw [Finset.card_univ,Fintype.card_perm]
  exact (Nat.factorial_le sz).trans (Nat.factorial_le_pow _)

theorem cramer_size (A : Matrix U U ℚ) (v x : U → ℚ) (i : U)
    (sz : Fintype.card U ≤ w) (ha : ∀ i j, Fraction (A i j) b)
    (hv : ∀ i, Fraction (v i) b) (d : A.det ≠ 0) (hx : A.mulVec x = v) :
    Fraction A.det (detBudget w b) ∧
    Fraction (A.updateCol i v).det (detBudget w b) ∧
    (A.updateCol i v).det / A.det = x i := by
  refine ⟨det_size A sz ha,det_size _ sz ?_,?_⟩
  · intro j k
    rw [Matrix.updateCol_apply]
    split
    · exact hv _
    · exact ha _ _
  · rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,← hx,
      Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
      Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ d]

end HasseCounting
