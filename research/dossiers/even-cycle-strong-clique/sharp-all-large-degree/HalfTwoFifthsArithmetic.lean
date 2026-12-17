import SharpGainHalfDense

namespace StrongCliqueWeighted

theorem half_two_fifths_geometry (K q l D : ℕ) (hK : 200 ≤ K)
    (hql : q+l=2*K+1) (hD : 5*D+15 ≤ 2*K) (hL : 5*l ≤ 3*K) :
    2*(l/3+1) ≤ q/2+1 ∧
    2*D+3*(l/3+1)+(3*(l/3+1)-(l+1)) ≤ q := by
  omega

theorem half_two_fifths_large (K q l D Δ b : ℕ) (hK : 200 ≤ K)
    (hql : q+l=2*K+1) (hD : 5*D+15 ≤ 2*K) (hL : 3*K < 5*l)
    (hΔ : 7*K-K/2+1 ≤ Δ) (hb : 2*b ≤ q*D) :
    l*(6*K)+b+1 ≤ l*Δ := by
  have h1 : 2*q ≤ 5*l := by omega
  have h2 := Nat.mul_le_mul_right D h1
  have h3 := Nat.mul_le_mul_left l hD
  rw [show 2*q*D = 2*(q*D) by ring,show 5*l*D = l*(5*D) by ring] at h2
  rw [Nat.mul_add,show l*(2*K)=2*(l*K) by ring] at h3
  have h4 : K+2 ≤ 2*((K+1)/2+1) := by omega
  have h5 := Nat.mul_le_mul_left l h4
  rw [Nat.mul_add,Nat.mul_comm l 2,show l*(2*((K+1)/2+1)) = 2*(l*((K+1)/2+1)) by ring] at h5
  have h6 : 6*K+((K+1)/2+1) ≤ Δ := by omega
  have h7 := Nat.mul_le_mul_left l h6
  rw [Nat.mul_add] at h7
  omega

theorem half_two_fifths_rich (K q l D Δ b : ℕ) (hK : 200 ≤ K)
    (hql : q+l=2*K+1) (hD : 5*D+15 ≤ 2*K) (hL : 5*l ≤ 3*K)
    (hΔ : 7*K-K/2+1 ≤ Δ) (hbD : 2*b ≤ q*D) (hbl : 2*b ≤ q*l) :
    l*(6*K)+b+l.choose 2 ≤ l*Δ+l*(q/3) := by
  have hChoose : 2*l.choose 2 = l*(l-1) := by
    cases l with
    | zero => simp
    | succ a =>
      have hh : 2*((a+1).choose 2 : ℤ) = ((a : ℤ)+1)*(a : ℤ) := by
        have hc := int_two_choose_two (a+1)
        push_cast at hc
        convert hc using 1 <;> ring
      exact_mod_cast hh
  by_cases hSmall : 2*l ≤ K
  · have hAdd : q*l+l*(l-1) ≤ 2*(l*K) := by
      cases l with
      | zero => simp
      | succ v =>
        have hh : q+v=2*K := by omega
        change q*(v+1)+(v+1)*v ≤ 2*((v+1)*K)
        calc
          _ = (v+1)*(q+v) := by ring
          _ ≤ 2*((v+1)*K) := by rw [hh]; exact le_of_eq (by ring)
    have hCost : b+l.choose 2 ≤ l*K := by omega
    have hΔ' : 7*K ≤ Δ+q/3 := by omega
    have hPay := Nat.mul_le_mul_left l hΔ'
    rw [Nat.mul_add, show l*(7*K)=l*(6*K)+l*K by ring] at hPay
    omega
  · have hq : q ≤ 3*l := by omega
    have hl2 : 1 ≤ l := by omega
    have hqD := Nat.mul_le_mul_right D hq
    rw [show 3*l*D=l*(3*D) by ring] at hqD
    have hResidual : 3*D+(l-1) ≤ 2*(Δ+q/3-6*K) := by omega
    have hp := Nat.mul_le_mul_left l hResidual
    rw [Nat.mul_add,show l*(2*(Δ+q/3-6*K))=2*(l*(Δ+q/3-6*K)) by ring] at hp
    have hCost : b+l.choose 2 ≤ l*(Δ+q/3-6*K) := by omega
    have heq : Δ+q/3-6*K+6*K=Δ+q/3 := by omega
    have hp' := congrArg (fun z : ℕ ↦ l*z) heq
    simp only [Nat.mul_add] at hp'
    omega

#print axioms half_two_fifths_geometry
#print axioms half_two_fifths_large
#print axioms half_two_fifths_rich
end StrongCliqueWeighted
