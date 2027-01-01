import URMPostorderSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
/-- Small product and sum bounds. The exponent tracks ordinary
degree in a single majorant for all the dimensions. -/
private structure Base where
  val : ℕ
  big : 2 ≤ val

private def Power (u : Base) (i x : ℕ) : Prop := x ≤ u.val ^ i

variable {u : Base} {i j x y : ℕ}

private theorem prod (a : Power u i x) (b : Power u j y) : Power u (i+j) (x*y) := by
  unfold Power
  rw [pow_add]
  exact Nat.mul_le_mul a b

private theorem sum (a : Power u i x) (b : Power u j y) : Power u (max i j + 1) (x+y) := by
  have pos : 0 < u.val := lt_of_lt_of_le (by decide) u.big
  have l := le_trans a (Nat.pow_le_pow_right pos (le_max_left i j))
  have r := le_trans b (Nat.pow_le_pow_right pos (le_max_right i j))
  unfold Power
  rw [pow_succ]
  exact le_trans (by rw [mul_two]; exact Nat.add_le_add l r)
    (Nat.mul_le_mul_left _ u.big)

private theorem smaller (a : Power u i x) (le : y ≤ x) : Power u i y := le.trans a

local infixl:65 " +ᵇᵈ " => sum
local infixl:70 " *ᵇᵈ " => prod

def envelope (b d w : ℕ) := 2^((attemptBits b + 4)*40) * (d+w+2)^40

/-- A coarse separated bound on both resources. In particular the
exponent of the input-size factor does not depend on the bag size. -/
theorem resources_le (b d w : ℕ) : timeBound b d w + spaceBound b d w ≤ envelope b d w := by
  let q := 2^(attemptBits b + 4) * (d+w+2)
  have left : 2^(attemptBits b + 4) ≤ q := le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have right : d+w+2 ≤ q := le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_le_of_lt (by positivity))
  have high : 16 ≤ q := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4 ≤ attemptBits b + 4 by omega)) left
  let u : Base := ⟨q,by omega⟩
  have small (n : ℕ) (h : n ≤ q) : Power u 1 n := by simpa only [Power,pow_one] using h
  have a := small 1 (by omega)
  have two := small 2 (by omega)
  have three := small 3 (by omega)
  have four := small 4 (by omega)
  have five := small 5 (by omega)
  have seven := small 7 (by omega)
  have eight := small 8 (by omega)
  have nine := small 9 (by omega)
  have sixteen := small 16 high
  have D := small d (by omega)
  have W := small w (by omega)
  have L := small (Nat.log 2 d) ((Nat.log_le_self _ _).trans (by omega))
  have top := small (2^attemptBits b)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans left)
  have num := smaller top (Nat.lt_two_pow_self (n := attemptBits b)).le
  have J := smaller num (show stateBits b ≤ attemptBits b by unfold attemptBits; omega)
  have H := smaller num (show branchBits b ≤ attemptBits b by unfold attemptBits; omega)
  have addr := smaller top (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show stateBits b ≤ attemptBits b by unfold attemptBits; omega))
  have S := smaller addr (states_power b)
  have C := smaller top ((branch_power b).trans (Nat.pow_le_pow_right (by decide)
    (by unfold attemptBits; omega)))
  have A := smaller top (attempts_power b)
  have B := smaller J (show b ≤ stateBits b by
    unfold stateBits
    exact le_trans (by omega : b ≤ 15*b+2) (le_mul_of_one_le_left (Nat.zero_le _) (by omega)))
  have c := num +ᵇᵈ (H *ᵇᵈ D +ᵇᵈ a)
  have P := J +ᵇᵈ ((W +ᵇᵈ a) +ᵇᵈ (c +ᵇᵈ a) *ᵇᵈ (D +ᵇᵈ a)) +ᵇᵈ a
  have F := S *ᵇᵈ P
  have Q := two +ᵇᵈ addr *ᵇᵈ (addr *ᵇᵈ (C *ᵇᵈ P))
  have K := three +ᵇᵈ two *ᵇᵈ B +ᵇᵈ four *ᵇᵈ B *ᵇᵈ B
  have T := K +ᵇᵈ a +ᵇᵈ (W +ᵇᵈ a)
  have dispatch := K *ᵇᵈ (four *ᵇᵈ Q) +ᵇᵈ five *ᵇᵈ Q
  have mul := seven *ᵇᵈ (W +ᵇᵈ a) +ᵇᵈ
    (D +ᵇᵈ a) *ᵇᵈ ((D +ᵇᵈ a) *ᵇᵈ ((c +ᵇᵈ a) +ᵇᵈ c *ᵇᵈ (eight *ᵇᵈ (c +ᵇᵈ a)) +ᵇᵈ seven *ᵇᵈ (c +ᵇᵈ a))) +ᵇᵈ a
  have best := two *ᵇᵈ (eight *ᵇᵈ (W +ᵇᵈ a) +ᵇᵈ four) +ᵇᵈ (three *ᵇᵈ (W +ᵇᵈ a) +ᵇᵈ a) +ᵇᵈ
    (D +ᵇᵈ a) *ᵇᵈ (nine *ᵇᵈ (c +ᵇᵈ a))
  have cell := sixteen *ᵇᵈ J +ᵇᵈ a +ᵇᵈ best +ᵇᵈ sixteen *ᵇᵈ P +ᵇᵈ two
  have unary := S *ᵇᵈ (four *ᵇᵈ Q +ᵇᵈ C *ᵇᵈ mul)
  have binary := S *ᵇᵈ (unary +ᵇᵈ S *ᵇᵈ C *ᵇᵈ mul)
  have node := four *ᵇᵈ Q +ᵇᵈ unary +ᵇᵈ binary +ᵇᵈ A *ᵇᵈ (S *ᵇᵈ cell)
  have root := S *ᵇᵈ (sixteen *ᵇᵈ J +ᵇᵈ a +ᵇᵈ a +ᵇᵈ four *ᵇᵈ P)
  have time := D *ᵇᵈ dispatch +ᵇᵈ (D *ᵇᵈ node +ᵇᵈ root) +ᵇᵈ (D *ᵇᵈ (two *ᵇᵈ T) +ᵇᵈ four *ᵇᵈ D *ᵇᵈ F)
  have tmp := smaller (A *ᵇᵈ P +ᵇᵈ F +ᵇᵈ node +ᵇᵈ (root +ᵇᵈ P)) (max_le (Nat.le_add_right _ _)
    (Nat.le_add_left _ _))
  have peak := J +ᵇᵈ K *ᵇᵈ Q +ᵇᵈ D *ᵇᵈ T +ᵇᵈ ((L +ᵇᵈ a) *ᵇᵈ F +ᵇᵈ tmp +ᵇᵈ Q +ᵇᵈ dispatch)
  have h : Power u 40 (timeBound b d w + spaceBound b d w) :=
    le_trans (time +ᵇᵈ peak) (Nat.pow_le_pow_right (show 0 < u.val by exact lt_of_lt_of_le (by decide) u.big)
      (by decide))
  unfold envelope
  rw [pow_mul,← mul_pow]
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.resources_le
