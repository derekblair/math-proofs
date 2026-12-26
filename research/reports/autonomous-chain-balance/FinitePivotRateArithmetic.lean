import Std.Tactic

namespace FinitePivotRate

def s1 : Nat → Nat
  | 0 => 0
  | n+1 => s1 n + (n+1)
def s2 : Nat → Nat
  | 0 => 0
  | n+1 => s2 n + (n+1)*(n+1)
def s3 : Nat → Nat
  | 0 => 0
  | n+1 => s3 n + (n+1)*(n+1)*(n+1)

theorem first_sum (n : Nat) : 2*s1 n=n*(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [s1,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    simp only [Nat.mul_add] at ih
    omega

theorem second_sum (n : Nat) : 6*s2 n=n*(n+1)*(2*n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [s2,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
    -- Normalize products carrying numeral factors before linear arithmetic.
    simp only [Nat.mul_comm n 2, Nat.mul_left_comm n 2] at *
    omega

theorem third_sum (n : Nat) : 4*s3 n=n*n*(n+1)*(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [s3,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
    omega

theorem amgm_nat (a b : Nat) : 4*a*b≤(a+b)*(a+b) := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le h
    rw [hd]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm d a]
    omega
  · obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le h
    rw [hd]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm b d]
    omega

theorem square_rate (n s : Nat) : 48*n*s*s≤(12*n+s*s)*(12*n+s*s) := by
  have h:=amgm_nat (12*n) (s*s)
  have e : 4*(12*n)*(s*s)=(4*12)*n*s*s := by ac_rfl
  rw [e] at h
  exact h

#print axioms first_sum
#print axioms second_sum
#print axioms third_sum
#print axioms amgm_nat
#print axioms square_rate
end FinitePivotRate
