import Std
namespace MajorityGate

theorem width_pigeonhole (n a b : Nat) (h : a+b ≤ n)
    (ha : n < 2*a) (hb : n < 2*b) : False := by omega

theorem k6_large_stabilizers :
    (3+3-1)*128 > 512 ∧ (2+2-1)*256 > 512 ∧
    (2+1-1)*512 > 512 := by decide

theorem sufficient_sum (a b h : Nat) (h' : h ≤ 64) (s : 577 ≤ a+b) :
    512 < a+b-h := by omega

theorem two_widths (a b h : Nat) (ha : 257 ≤ a) (hb : 257 ≤ b)
    (hh : h ∈ [1,2,4,8,16,32,64]) :
    512 < (((a+h-1)/h)+((b+h-1)/h)-1)*h := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem ambient_size : 2^(2*(6-1)) = 1024 ∧ 2*512 = 1024 := by decide

#print axioms width_pigeonhole
#print axioms k6_large_stabilizers
#print axioms sufficient_sum
#print axioms ambient_size
#print axioms two_widths
end MajorityGate
