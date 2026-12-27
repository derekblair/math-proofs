import MathProofs.HasseJump.AnchorRemainders
import Mathlib.Tactic.NormNum

/-! # The arithmetic on one report over a prime field -/

namespace HasseJump.AnchorOrder.Arithmetic

variable {p : ℕ} [Fact p.Prime]

private theorem inverse_power (u : ZMod p) (hu : u ≠ 0) : u^(p-2) = u⁻¹ := by
  have hp := (Fact.out : p.Prime).two_le
  have one : u^(p-2) * u = 1 := by
    rw [← pow_succ,show p - 2 + 1 = p - 1 by omega,ZMod.pow_card_sub_one_eq_one hu]
  calc
    u^(p-2) = u^(p-2) * (u * u⁻¹) := by rw [mul_inv_cancel₀ hu,mul_one]
    _ = u⁻¹ := by rw [← mul_assoc,one,one_mul]

private theorem sign_eq (m k : ℕ) :
    ((p-1 : ℕ) : ZMod p)^(k+1) = (((-1 : ℤ)^(4*m+k+1) : ℤ) : ZMod p) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [Nat.cast_sub (by omega : 1 ≤ p),ZMod.natCast_self,Nat.cast_one,zero_sub,
    Int.cast_pow,Int.cast_neg,Int.cast_one,add_assoc (4*m) k 1,
    pow_add (-1 : ZMod p) (4*m) (k+1),pow_mul]
  norm_num

/-- The input only needs the residue of the answer. The extra multiple
of four in the source exponent can be dropped without computing m. -/
theorem decode_eq (k K n m a : ℕ) (ds : List ℕ)
    (hu : ((unitPart K p n : ℕ) : ZMod p) ≠ 0) :
    decode (k,K,ds) (p,n,a % modulus p) =
      ((((-1 : ℤ)^(4*m+k+1) : ℤ) : ZMod p) *
        (((unitPart K p n : ℕ) : ZMod p)⁻¹ *
          (((K.factorial * ds.prod : ℕ) : ZMod p) * (a : ZMod p)))).val := by
  have hp := (Fact.out : p.Prime).pos
  have residue : ((a % p : ℕ) : ZMod p) = a := by
    rw [← ZMod.val_natCast,ZMod.natCast_zmod_val]
  simp only [decode,modulus_eq hp]
  rw [← ZMod.val_natCast,Nat.cast_mul,Nat.cast_pow,sign_eq m k,
    Nat.cast_mul,Nat.cast_pow,inverse_power _ hu,Nat.cast_mul,residue]

end HasseJump.AnchorOrder.Arithmetic
