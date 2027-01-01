import MathProofs.DyadicRank.StoredFastSquareStock

/-! Two input mixtures per child and one output mixture per
parent cell. All 48 child products are used without recomputation. -/
namespace DyadicRank.StoredFast

def squareFee (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => 48*squareFee b m + 20000*(b+1)*16^m

def childFee (b m : ℕ) := 16^m*(64*(b+1)) + 16^m*(64*(b+1)) + squareFee b m

theorem squareFee_step (b m : ℕ) :
    48*childFee b m + 16^(m+1)*(192*(b+1)) ≤ squareFee b (m+1) := by
  rw [childFee,squareFee,pow_succ]
  calc
    _ = 48*squareFee b m + 9216*(b+1)*16^m := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : (9216:ℕ) ≤ 20000))) _

theorem squareFee_eq (b m : ℕ) :
    squareFee b m + 625*(b+1)*16^m = 48^m*(1+625*(b+1)) := by
  induction m with
  | zero => simp [squareFee]
  | succ m ih =>
    rw [squareFee,pow_succ (16:ℕ),pow_succ (48:ℕ)]
    calc
      _ = 48*(squareFee b m + 625*(b+1)*16^m) := by ring
      _ = _ := by rw [ih]; ring

theorem squareFee_le (b m : ℕ) : squareFee b m ≤ 48^m*(10000*(b+1)) := by
  refine ((Nat.le_add_right _ _).trans_eq (squareFee_eq b m)).trans ?_
  exact Nat.mul_le_mul_left _ (by omega)

end DyadicRank.StoredFast
