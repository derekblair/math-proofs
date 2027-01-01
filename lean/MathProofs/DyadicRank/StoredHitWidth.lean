import MathProofs.DyadicRank.RemainderTree

/-! Choose the address width before running the scan. The pointer
table is itself addressed with words of that width. -/
namespace DyadicRank.StoredHit
open Batch (bits lt_two_pow)

def width (b c k D : ℕ) := 2*(bits (c+k+D+D*(D*b))+1)

theorem width_spec (b c k D : ℕ) :
    let A := width b c k D
    0 < A ∧ c+D*(D*b) < 2^A ∧ k+D*A < 2^A := by
  let L := c+k+D+D*(D*b)
  let v := bits L + 1
  have h : L < 2^v := (lt_two_pow L).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have he : 2*v ≤ 2^v := by
    rw [Nat.mul_comm,show 2^v = 2^(bits L)*2 from pow_succ _ _]
    exact Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self (n := bits L))
  have hp : 0 < 2*v := by unfold v; omega
  change 0 < 2*v ∧ c+D*(D*b) < 2^(2*v) ∧ k+D*(2*v) < 2^(2*v)
  refine ⟨hp,lt_of_le_of_lt (show c+D*(D*b) ≤ L by unfold L; omega)
    (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),?_⟩
  have ht : k+D < 2^v := lt_of_le_of_lt (by unfold L; omega) h
  calc
    _ ≤ (k+D)*(2*v) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hp) le_rfl
    _ < 2^v*(2*v) := Nat.mul_lt_mul_of_pos_right ht hp
    _ ≤ 2^v*2^v := Nat.mul_le_mul_left _ he
    _ = _ := by rw [← pow_add,two_mul]

end DyadicRank.StoredHit
