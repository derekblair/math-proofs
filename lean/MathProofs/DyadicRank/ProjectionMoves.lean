import MathProofs.DyadicRank.ScreenedInverse
import MathProofs.DyadicRank.MomentTraffic

/-! Operand transfers for the shared inverse and rectangular grid.
Permutations, restriction and zero extension are views. The cropped
product (including binary low-bit extraction) gets a read and a write. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open MomentGrid

def layerMoves (m : ℕ) :=
  7*moves (Nat.clog 4 (2^m)) + (7*2+4*6)*(2^m)^2 + 6

def inverseMoves (B : ℕ) : ℕ → ℕ
  | 0 => (2*B+1)*6
  | m+1 => 4*inverseMoves B m + 3*layerMoves (m+1)

theorem layerMoves_le (B m : ℕ) (hb : 1 ≤ B) :
    layerMoves m * (B+1) ≤ 5 * Rank48.layer B m := by
  have h := moves_le B (Nat.clog 4 (2^m)) hb
  have hp : 2*(B+1) ≤ SevenWords.price B := by unfold SevenWords.price; omega
  have ht := Nat.mul_le_mul_left (5*(4*(2^m)^2+1)) hp
  unfold layerMoves Rank48.layer
  linarith only [h,ht,Nat.zero_le (Rank48.budget B (Nat.clog 4 (2^m))),
    Nat.zero_le ((2^m)^2*(B+1)),Nat.zero_le (B+1)]

theorem inverseMoves_le (B m : ℕ) (hb : 1 ≤ B) :
    inverseMoves B m * (B+1) ≤ 5 * Quadrants.work B m := by
  induction m with
  | zero =>
    rw [inverseMoves,Quadrants.work,mul_assoc,← mul_assoc 5,mul_comm 5,mul_assoc _ 5]
    exact Nat.mul_le_mul_left _ (by unfold SevenWords.price; omega)
  | succ m ih =>
    rw [inverseMoves,Quadrants.work]
    linarith only [ih,layerMoves_le B (m+1) hb]

def arithmetic (B x s : ℕ) :=
  Quadrants.work B (Nat.clog 2 s) + MomentGrid.columns B s x s s

def operands (B x s : ℕ) :=
  inverseMoves B (Nat.clog 2 s) + gridMoves s x s s

def calculation (B α x s : ℕ) :=
  arithmetic B x s + operands B x s * (B+α+1)

theorem calculation_le (B α x s : ℕ) (hb : 1 ≤ B) :
    calculation B α x s ≤ arithmetic B x s * factor B α := by
  apply traffic_le
  rw [operands,arithmetic,add_mul,mul_add 5]
  exact Nat.add_le_add (inverseMoves_le _ _ hb) (gridMoves_le _ _ _ _ _ hb)

end DyadicRank.Cache.Slots.Deferred.Direct
