import MathProofs.DyadicRank.StoredNetSquareRun

/-! A scalar product needs two copies and one multiplication.
Above it the earlier square recurrence covers all table entries. -/
namespace DyadicRank.StoredNet
open StoredFast (squareFee squareFee_eq)

def squareCharge (b m : ℕ) := squareFee b m + 4*48^m

theorem squareCharge_le (b m : ℕ) :
    squareCharge b m ≤ 48^m*(10000*(b+1)) := by
  have h := (Nat.le_add_right _ _).trans_eq (squareFee_eq b m)
  refine (Nat.add_le_add_right h (4*48^m)).trans ?_
  rw [mul_comm 4 (48^m),← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem cell_card (X : Type) [Fintype X] (m : ℕ) :
    Fintype.card (Cell X m) = Fintype.card X * 16^m := by
  simp only [Cell,Fintype.card_prod,Fintype.card_fin,← mul_pow,show (4:ℕ)*4 = 16 by decide]

theorem squareCharge_step (X : Type) [Fintype X] (b m : ℕ) :
    Fintype.card (Sides (Branch X) m) * (96*(b+1)) +
    Fintype.card (Branch X) * squareCharge b m +
    Fintype.card (Cell X (m+1)) * (288*(b+1)) ≤
      Fintype.card X * squareCharge b (m+1) := by
  unfold Sides
  rw [Fintype.card_sum,cell_card,cell_card]
  simp only [Branch,Fintype.card_prod,Fintype.card_fin]
  unfold squareCharge
  rw [squareFee,pow_succ (48:ℕ),pow_succ (16:ℕ)]
  calc
    _ = Fintype.card X *
        (48*squareFee b m + 13824*(b+1)*16^m + 4*(48^m*48)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : (13824:ℕ) ≤ 20000))) _) _)

end DyadicRank.StoredNet
