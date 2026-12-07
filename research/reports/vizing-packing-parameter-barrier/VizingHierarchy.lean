import Mathlib
namespace VizingHierarchy
def top (k r L : ℕ) := k*(L/r)+L%r
def out (k M : ℕ) := 2*k*M/(k+1)

theorem out_add_lower (k M a : ℕ) (hk : 1≤k) :
    out k M + a ≤ out k (M+a) := by
  unfold out
  rw [← Nat.add_mul_div_left (2*k*M) a (by omega : 0<k+1)]
  apply Nat.div_le_div_right
  have hh : (k+1)*a ≤ 2*k*a := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem out_add_upper (k M a : ℕ) :
    out k (M+a) ≤ out k M + 2*a := by
  unfold out
  rw [← Nat.add_mul_div_left (2*k*M) (2*a) (by omega : 0<k+1)]
  apply Nat.div_le_div_right
  nlinarith

theorem out_add_r (k r M : ℕ) (hk : 2*r ≤ k+1) :
    out k (M+r) ≤ out k M+k := by
  unfold out
  rw [← Nat.add_mul_div_left (2*k*M) k (by omega : 0<k+1)]
  apply Nat.div_le_div_right
  have hh := Nat.mul_le_mul_right k hk
  nlinarith

theorem top_add_r (k r L : ℕ) (hr : 0<r) : top k r (L+r) = top k r L+k := by
  unfold top
  have hd : (L+r)/r = L/r+1 := by
    simpa using Nat.add_mul_div_left L 1 hr
  have hm : (L+r)%r = L%r := by simp
  rw [hd,hm,Nat.mul_add,Nat.mul_one]
  omega

theorem smallM (k r L M : ℕ) (hr : 2≤r) (hk : 2*r≤k+1) (hM : M<r) :
    top k r L + out k M ≤ k*((L+M)/r) + out k ((L+M)%r) := by
  have hr0 : 0<r := by omega
  let a := L%r
  have ha : a<r := Nat.mod_lt _ hr0
  have hm : M%r=M := Nat.mod_eq_of_lt hM
  have hd : M/r=0 := Nat.div_eq_of_lt hM
  unfold top
  rw [Nat.add_div hr0, Nat.add_mod L M r, hm,hd]
  change k*(L/r)+a+out k M ≤ k*(L/r+0+(if r≤a+M then 1 else 0)) + out k ((a+M)%r)
  by_cases h : r≤a+M
  · rw [if_pos h]
    have hab : a+M-r<r := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hab]
    have hB : M=(a+M-r)+(r-a) := by omega
    have hh := out_add_upper k (a+M-r) (r-a)
    rw [← hB] at hh
    have h1 : a+2*(r-a)≤k := by omega
    rw [Nat.add_zero, Nat.mul_add,Nat.mul_one]
    omega
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega : a+M<r)]
    have hh := out_add_lower k M a (by omega)
    rw [Nat.add_comm M a] at hh
    simp only [Nat.add_zero]
    omega

theorem maximum_bound (k r L M : ℕ) (hr : 2≤r) (hk : 2*r≤k+1) :
    top k r L + out k M ≤ k*((L+M)/r) + out k ((L+M)%r) := by
  induction M using Nat.strong_induction_on generalizing L with
  | h M ih =>
    by_cases hh : M<r
    · exact smallM k r L M hr hk hh
    · have hM : M-r<M := by omega
      have hrec := ih (M-r) hM (L+r)
      have hEq : (L+r)+(M-r)=L+M := by omega
      rw [hEq,top_add_r k r L (by omega)] at hrec
      have ho := out_add_r k r (M-r) hk
      rw [Nat.sub_add_cancel (by omega : r≤M)] at ho
      omega

end VizingHierarchy
#print axioms VizingHierarchy.maximum_bound
