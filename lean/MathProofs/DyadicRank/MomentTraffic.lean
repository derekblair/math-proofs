import MathProofs.DyadicRank.MomentVisit

/-! Logical reads and writes for a shared arithmetic schedule. Addresses
have a supplied width. Padding and submatrix views are wiring. -/
namespace DyadicRank.MomentGrid

/-- Two reads and a write for a scalar product. A term of a linear
combination costs a product and an addition, including coefficient,
temporary and partial sum accesses. -/
def moves : ℕ → ℕ
  | 0 => 3
  | m+1 => 48*moves m + (2*48*16+16*48)*(4^m)^2*6

theorem moves_le (B m : ℕ) (hb : 1 ≤ B) :
    moves m * (B+1) ≤ 3 * Rank48.budget B m := by
  induction m with
  | zero =>
    rw [moves,Rank48.budget,Bits.productCost]
    have h := Nat.mul_le_mul_left (4*(B+1)) hb
    omega
  | succ m ih =>
    rw [moves,Rank48.budget,add_mul,mul_assoc 48,mul_assoc _ 6]
    have hp : 6*(B+1) ≤ 3*SevenWords.price B := by unfold SevenWords.price; omega
    have ht := Nat.mul_le_mul_left ((2*48*16+16*48)*(4^m)^2) hp
    linarith only [ih,ht]

/-- Gather two words into each pair of input lanes, read and write
the cropped result (or its low bit), then add to the output tile. -/
def gridMoves (d x k y : ℕ) :=
  TileGrid.count x d * TileGrid.count k d * TileGrid.count y d *
    (moves (Nat.clog 4 d) + d^2*(2*2+2+3))

theorem gridMoves_le (B d x k y : ℕ) (hb : 1 ≤ B) :
    gridMoves d x k y * (B+1) ≤ 5 * columns B d x k y := by
  unfold gridMoves columns
  rw [mul_assoc (_ * _ * _),← mul_assoc 5,mul_comm 5,mul_assoc _ 5]
  apply Nat.mul_le_mul_left
  rw [add_mul]
  have h := moves_le B (Nat.clog 4 d) hb
  linarith only [h,Nat.zero_le (Rank48.budget B (Nat.clog 4 d)),Nat.zero_le (d^2*(B+1))]

/-- One address per transfer, rounded up to whole groups of B+1 bits. -/
def bus (B α : ℕ) := 1 + (α+B)/(B+1)

def factor (B α : ℕ) := 1 + 5*bus B α

theorem traffic_le (B α c t : ℕ) (ht : t*(B+1) ≤ 5*c) :
    c + t*(B+α+1) ≤ c*factor B α := by
  have h : α ≤ (α+B)/(B+1)*(B+1) := by
    have h₁ := Nat.div_add_mod (α+B) (B+1)
    have h₂ := Nat.mod_lt (α+B) (Nat.succ_pos B)
    rw [mul_comm] at h₁
    omega
  have he : B+α+1 ≤ (B+1)*bus B α := by
    rw [bus,mul_add,mul_one,mul_comm (B+1) (_ / _)]
    omega
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left t he) c).trans ?_
  rw [← mul_assoc t]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) c).trans_eq (by unfold factor; ring)

theorem scalarMoves_le (B k : ℕ) :
    (3*k)*(B+1) ≤ 5*(k*Hier.opColumns B) := by
  unfold Hier.opColumns
  have h := Nat.le_mul_of_pos_right (k*(B+1)) (show 0 < 2*B+1 by omega)
  linarith only [h,Nat.zero_le (k*(B+1))]

end DyadicRank.MomentGrid
