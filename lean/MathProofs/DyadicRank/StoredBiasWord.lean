import MathProofs.DyadicRank.SignedArray
import MathProofs.DyadicRank.Wide
import MathProofs.DyadicRank.RemainderTree

/-! The last CRT register contains x = z+B. Generate one h-bit
complement of B, then add it to each x with carry-in one. The result
already has the destination bias. No signed intermediate is stored. -/
namespace DyadicRank.StoredBias
open Arena (Word narrow)
open Batch (bits)
variable {h B x : ℕ}

def invert : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | h+1, y =>
    let z := invert h (y/2)
    (1-y%2+2*z.1,z.2+1)

theorem invert_spec (hb : B < 2^h) : invert h B = (2^h-1-B,h) := by
  induction h generalizing B with
  | zero => simp [invert]
  | succ h ih =>
    rw [pow_succ] at hb
    rw [invert,ih (B := B/2) (by omega),pow_succ]
    exact Prod.ext (by dsimp; omega) rfl

def encode (h mask x : ℕ) : Word (h+1) × ℕ :=
  let r := Bits.adc (h+1) x mask 1
  (narrow (h+1) r.1,r.2)

theorem encode_spec (hb : B < 2^h) (hx : x ≤ 2*B) :
    encode h (invert h B).1 x = (Cache.bias h ((x : ℤ)-B),h+1) := by
  have hw : 2^(h+1) = 2^h*2 := pow_succ _ _
  have he : x+(2^h-1-B)+1 = ((x : ℤ)-B+(2^h : ℕ)).toNat := by omega
  simp only [encode,invert_spec hb,Bits.adc_spec (h+1) x (2^h-1-B) 1
    (by omega) (by omega) (by decide),he,Cache.bias]

theorem width {k : ℕ} (hk : 2*B < 2^(k+1)) : bits B+1 ≤ k+1 := by
  rw [pow_succ] at hk
  exact Nat.succ_le_succ (Nat.clog_le_of_le_pow (by omega : B+1 ≤ 2^k))

end DyadicRank.StoredBias
