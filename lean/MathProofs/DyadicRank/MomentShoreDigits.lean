import MathProofs.DyadicRank.MomentShoreProgram

/-! Convert the height and the upper bound on the number of local
signatures to an instruction coefficient per vertex. -/
noncomputable section
namespace DyadicRank.MomentShore
open Batch (bits)
variable {n r q : ℕ}

def multiplier (h k q : ℕ) :=
  2*((11+2^k*(4*(q+q+1)^k+2))*(h+1))^k

theorem tree_rows (o : Order (Fin n)) : 2^depth o ≤ (n+1)*2 := by
  rw [Arena.depth_eq,Route.height]
  by_cases hn : n = 0
  · subst n
    decide
  · have h := Fermat.two_pow_clog_lt (Nat.pos_of_ne_zero hn)
    omega

theorem per_row (o : Order (Fin n)) (k : ℕ) (hq : 2^r ≤ q) :
    allowance k r (depth o) k ≤ (n+1)*multiplier (bits n) k q := by
  have hd : depth o ≤ bits n := by
    rw [Arena.depth_eq]
    exact MomentWidth.clog_digits n
  have hs : step k r ≤ 11+2^k*(4*(q+q+1)^k+2) := by
    unfold step fan
    gcongr
  exact (Nat.mul_le_mul (tree_rows o) (Nat.pow_le_pow_left
    (Nat.mul_le_mul hs (Nat.succ_le_succ hd)) k)).trans_eq (by simp only [multiplier,Nat.succ_eq_add_one]; ring)

theorem count_digits {L g : ℕ} (h : L ≤ (n+1)*g) :
    bits L ≤ bits n + 1 + bits g :=
  (Batch.bits_mono h).trans (MomentWidth.mul_digits (MomentWidth.succ_digits n) le_rfl)

def rowsPrice (n g h u p : ℕ) :=
  let d := h+1+bits g
  let a := MomentSingle.gatePrice h d u p
  let b := MomentSingle.vertexPrice h d u p
  n*(g*a+b) + (g*a + MomentSingle.price 0 0 h d u p)

theorem absorb {L g : ℕ} (h : L ≤ (n+1)*g) (u p : ℕ) :
    MomentSingle.price n L (bits n) (bits n+1+bits g) u p ≤
      rowsPrice n g (bits n) u p := by
  rw [MomentSingle.price_eq]
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _).trans_eq ?_
  dsimp only [rowsPrice]
  ring

end DyadicRank.MomentShore
