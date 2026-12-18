import Std
namespace SplitRigidity

-- The Fourier and Markov bounds for one 12,000-variable block.
theorem fourier_block : (2 : Nat)*99^100 < 100^100 := by decide
theorem fourier_block_lift : (22 : Nat) < 2^10 := by decide
theorem markov_block_small : (11 : Nat)*2401^32 < 2592^32 := by decide
theorem bad_fraction (M : Nat) (h : 24 < M) : 6*(M+8) < 8*M := by omega
theorem cosine_taylor : (24 : Nat)*16^4 < 100*(9*12*16^2-81) := by decide

theorem quotient_cancellation (m i j r s : Int) :
    (i*m+r)+(j*m+(m-1-s)) - (i+j)*m ≥ m-1 ↔ r ≥ s := by
  rw [Int.add_mul]
  omega

theorem two_block_room (d k : Nat) (h : 2*k ≤ d) (hk : 0 < k) :
    2 ≤ d / k := by
  apply (Nat.le_div_iff_mul_le hk).2
  exact h

#print axioms fourier_block
#print axioms fourier_block_lift
#print axioms markov_block_small
#print axioms bad_fraction
#print axioms cosine_taylor
#print axioms quotient_cancellation
#print axioms two_block_room
end SplitRigidity
