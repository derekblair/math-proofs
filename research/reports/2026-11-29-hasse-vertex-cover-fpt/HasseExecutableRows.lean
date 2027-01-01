import HasseQuotient

/-! The concrete row evaluator and Cramer solve. Only the
correctness proof mentions the abstract linear map and the
classical row equivalence. -/
namespace HasseCounting.Exec
open CoMoMSquareSystem CoMoMIndexAdapter

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def lhs (D : K → J → ℚ) (m : K → ℚ) (x : Unknown J K → ℚ) : Row J K → ℚ
  | .inl (k,a) => x (k,liftBelow a) - ∑ r, D k r * x (k,liftStep a r)
  | .inr (r,a) => ∑ k, m k * D k r * x (k,liftStep a r)

omit [DecidableEq K] in
theorem lhs_eq (D : K → J → ℚ) (m : K → ℚ) (x : Unknown J K → ℚ) :
    lhs D m x = systemOp D m x := by
  funext i
  rcases i with ⟨k,a⟩|⟨r,a⟩
  · exact (systemOp_ce D m x k a).symm
  · exact (systemOp_pc D m x r a).symm

def column (D : K → J → ℚ) (m : K → ℚ) (i : Unknown J K) : Row J K → ℚ :=
  lhs D m (Pi.single i 1)

theorem column_eq (D : K → J → ℚ) (m : K → ℚ) (i : Unknown J K) (j : Row J K) :
    column D m i j = systemMatrix D m j i := by
  classical
  unfold column systemMatrix
  simp only [lhs_eq,LinearMap.toMatrix'_apply]
  apply congrArg (fun v => systemOp D m v j)
  congr 1
  exact Subsingleton.elim _ _

def stepSolve (D : K → J → ℚ) (m : K → ℚ) (rhs : Row J K → ℚ) : Unknown J K → ℚ :=
  letI := offsetEnum J (Fintype.card K)
  letI := belowEnum J (Fintype.card K)
  reorder (U := Unknown J K) (V := Row J K)
    (Fintype.card_congr (squareIndexEquiv J K)) (column D m) rhs

theorem stepSolve_eq (D : K → J → ℚ) (m : K → ℚ) (rhs : Row J K → ℚ)
    (hm : ∀ k, m k ≠ 0)
    (minor : ∀ T : Finset J, T.Nonempty → T.card ≤ Fintype.card K → LocalMinors D T) :
    stepSolve D m rhs = exactArraySolve D m rhs := by
  unfold stepSolve
  rw [reorder_any (squareIndexEquiv J K) (inferInstance : Fintype (Unknown J K))]
  let A := squareSystemMatrix D m
  let b := rhs ∘ squareIndexEquiv J K
  let x := exactArraySolve D m rhs
  have hx : A.mulVec x = b := by
    funext i
    exact (squareSystemMatrix_mulVec D m x i).trans
      (congrFun (exactArraySolve_correct D m hm minor rhs) _)
  have ha : (fun j k => column D m k (squareIndexEquiv J K j) :
      Matrix (Unknown J K) (Unknown J K) ℚ) = A := by
    ext i j
    exact column_eq _ _ _ _
  funext i
  unfold quotient
  dsimp only
  rw [ha]
  change (A.updateCol i b).det / A.det = x i
  rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,← hx,
    Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ (squareSystemMatrix_det_ne_zero D m hm minor)]

end HasseCounting.Exec
