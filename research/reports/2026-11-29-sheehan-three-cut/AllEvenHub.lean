import Std
namespace AllEvenHub
theorem hub_parity (p c n : Nat) (h : (p + (if n % 2 = 0 then c else 0)) % 2 = 0) :
    p % 2 = (if n % 2 = 0 then c % 2 else 0) := by
  by_cases z : n % 2 = 0
  · simp [z] at h ⊢
    omega
  · simpa [z] using h
theorem multi_path_cover_even (d f : Nat) : (2 ^ (d+1) * f) % 2 = 0 := by
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm  (2 ^ d) 2 f]
  omega
theorem path_total_even (n p c : Nat) (hn : n % 2 = 0) (pos : 0 < n)
    (h : ((n-1)*p + n*c) % 2 = 0) : p % 2 = 0 := by
  rw [Nat.add_mod, Nat.mul_mod (n-1), Nat.mul_mod n, hn] at h
  have hx : (n-1)%2=1 := by omega
  simp [hx] at h
  omega
#print axioms hub_parity
#print axioms multi_path_cover_even
#print axioms path_total_even
end AllEvenHub
