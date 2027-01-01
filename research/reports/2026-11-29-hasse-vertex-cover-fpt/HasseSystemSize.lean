import HasseDeterminants

/-! Evaluate the two kinds of system row with explicit fraction
bounds. Testing on indicator vectors gives the matrix entries.
Testing on the normalized solution also bounds the actual right
side independently of the signs of inactive targets. -/
namespace HasseCounting
open CoMoMSquareSystem

def rowBudget (w b : ℕ) := b+w*(b+b+1)+1+w*(b+b+b+1)

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K]
    {w b : ℕ} {D : K → J → ℚ} {m : K → ℚ}

theorem row_size (hj : Fintype.card J ≤ w) (hk : Fintype.card K ≤ w)
    (hd : ∀ k j, Fraction (D k j) b) (hm : ∀ k, Fraction (m k) b)
    (x : Unknown J K → ℚ) (hx : ∀ u, Fraction (x u) b) (i : Row J K) :
    Fraction (systemOp D m x i) (rowBudget w b) := by
  cases i with
  | inl p =>
    obtain ⟨k,a⟩ := p
    rw [systemOp_ce,sub_eq_add_neg]
    have z := Fraction.sum Finset.univ (fun j => D k j * x (k,liftStep a j))
      (fun j _ => (hd k j).mul (hx _))
    have t := z.mono (Nat.mul_le_mul_right _ (Finset.card_univ.le.trans hj))
    exact ((hx _).add t.neg).mono (Nat.le_add_right _ _)
  | inr p =>
    obtain ⟨j,a⟩ := p
    rw [systemOp_pc]
    have z := Fraction.sum Finset.univ (fun k => m k * D k j * x (k,liftStep a j))
      (fun k _ => ((hm k).mul (hd k j)).mul (hx _))
    exact z.mono ((Nat.mul_le_mul_right _ (Finset.card_univ.le.trans hk)).trans
      (Nat.le_add_left _ _))

theorem system_size (hj : Fintype.card J ≤ w) (hk : Fintype.card K ≤ w)
    (hd : ∀ k j, Fraction (D k j) b) (hm : ∀ k, Fraction (m k) b)
    (i j : Unknown J K) :
    Fraction (squareSystemMatrix D m i j) (rowBudget w b) := by
  classical
  unfold squareSystemMatrix systemMatrix
  rw [LinearMap.toMatrix'_apply]
  apply row_size hj hk hd hm
  intro u
  rw [Pi.single_apply]
  split
  · simpa using (Fraction.nat (x := 1) (l := b) (Nat.succ_le_of_lt (by positivity)))
  · simpa using (Fraction.nat (x := 0) (l := b) (Nat.zero_le _))

end HasseCounting
