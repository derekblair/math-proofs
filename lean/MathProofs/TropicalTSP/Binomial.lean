import MathProofs.TropicalTSP.Recurrence
import Mathlib.Data.Nat.Choose.Central

/-! Uniform split bounds. For fixed d the ratios of successive
J(d,p)/4^p decrease, so the minimum is at one of the endpoints. -/
namespace TSP
open Nat
variable {p d : ℕ}

lemma central_upper (p : ℕ) : (p+1) * centralBinom p ^ 2 ≤ 16^p := by
  induction p with
  | zero => decide
  | succ p ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (p+1)^2 by positivity)
    have h : (2*p+1)^2*(p+2) ≤ 4*(p+1)^3 := by nlinarith
    calc
      _ = ((p+1) * centralBinom (p+1))^2 * (p+2) := by ring
      _ = 4 * ((2*p+1)^2*(p+2)) * centralBinom p ^ 2 := by
        rw [succ_mul_centralBinom_succ]; ring
      _ ≤ 4 * (4*(p+1)^3) * centralBinom p ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = (p+1)^2 * (((p+1) * centralBinom p ^ 2)*16) := by ring
      _ ≤ _ := by rw [pow_succ 16]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)

lemma central_lower (hp : 0 < p) : 16^p ≤ 4*p * centralBinom p ^ 2 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p+1 by omega)
    have h : 4*p*(p+1) ≤ (2*p+1)^2 := by nlinarith
    calc
      _ = (p+1) * (16^p*16) := by rw [pow_succ]
      _ ≤ (p+1) * ((4*p * centralBinom p ^ 2)*16) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
      _ = 16 * (4*p*(p+1)) * centralBinom p ^ 2 := by ring
      _ ≤ 16 * (2*p+1)^2 * centralBinom p ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = 4 * ((p+1) * centralBinom (p+1))^2 := by rw [succ_mul_centralBinom_succ]; ring
      _ = _ := by ring

lemma balanced (hp : 0 < p) (hl : 2*p ≤ d) (hu : d ≤ 2*p+1) :
    p * centralBinom p ≤ 2 * J d p ∧ J d p ≤ p * centralBinom p := by
  rcases show d = 2*p ∨ d = 2*p+1 by omega with rfl | rfl
  · have he := choose_mul_succ_eq (2*p-1) p
    rw [show 2*p-1+1=2*p by omega,show 2*p-p=p by omega,mul_comm _ (2*p),
      mul_comm ((2*p).choose p) p] at he
    rw [centralBinom_eq_two_mul_choose,J]
    rw [mul_assoc] at he
    omega
  · rw [J,Nat.add_sub_cancel,centralBinom_eq_two_mul_choose]
    omega

lemma J_upper (hd : 1 < d) : J d (d/2)^2 ≤ d * 4^d := by
  let p := d/2
  have hb := balanced (show 0 < p by omega) (by omega : 2*p ≤ d) (by omega)
  calc
    _ ≤ (p * centralBinom p)^2 := Nat.pow_le_pow_left hb.2 _
    _ = p * (p * centralBinom p ^ 2) := by ring
    _ ≤ d * 16^p := Nat.mul_le_mul (by omega)
      ((Nat.mul_le_mul_right _ (Nat.le_succ p)).trans (central_upper p))
    _ ≤ _ := by
      rw [show (16:ℕ)=4^2 by decide,← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma last_bound (hp : 0 < p) (hl : 2*p ≤ d) (hu : d ≤ 2*p+1) :
    d * 16^p ≤ 64 * J d p ^ 2 := by
  calc
    _ ≤ 4*p * (4*p * centralBinom p ^ 2) := Nat.mul_le_mul (by omega) (central_lower hp)
    _ = 16 * (p * centralBinom p)^2 := by ring
    _ ≤ 16 * (2 * J d p)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (balanced hp hl hu).1 _)
    _ = _ := by ring

lemma J_step (d p : ℕ) : J d (p+1) * p = J d p * (d-1-p) := by
  rw [J,J,mul_comm (p+1),choose_succ_right_eq]
  ring

lemma rising (hp : 0 < p) (hr : 4*p ≤ d-1-p) : d * 16^p ≤ 64 * J d p ^ 2 := by
  induction p, hp using Nat.le_induction with
  | base =>
    change d * 16^1 ≤ 64 * J d 1 ^ 2
    rw [J,choose_one_right,one_mul,pow_one]
    nlinarith [show d ≤ 2*(d-1) by omega,show 1 ≤ d-1 by omega]
  | succ p hp ih =>
    have hj : 4 * J d p ≤ J d (p+1) := by
      apply Nat.le_of_mul_le_mul_right _ hp
      rw [J_step,mul_comm 4,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    calc
      _ = d * 16^p * 16 := by rw [pow_succ, mul_assoc]
      _ ≤ 64 * J d p ^ 2 * 16 := Nat.mul_le_mul_right _ (ih (by omega))
      _ = 64 * (4 * J d p)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)

lemma falling {p d : ℕ} (hp : 0 < p) (hl : 2*p ≤ d) (hr : d-1-p ≤ 4*p) :
    d * 16^p ≤ 64 * J d p ^ 2 := by
  by_cases hu : d ≤ 2*p+1
  · exact last_bound hp hl hu
  have hj : J d (p+1) ≤ 4 * J d p := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [J_step,mul_comm 4,mul_assoc]
    exact Nat.mul_le_mul_left _ hr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16 by decide)
  calc
    _ = d * 16^(p+1) := by rw [pow_succ,mul_assoc]
    _ ≤ 64 * J d (p+1)^2 := falling (by omega) (by omega) (by omega)
    _ ≤ 64 * (4 * J d p)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)
    _ = _ := by ring
termination_by d-p
decreasing_by omega

theorem J_lower (hp : 0 < p) (hl : 2*p ≤ d) : d * 16^p ≤ 64 * J d p ^ 2 :=
  (le_total (4*p) (d-1-p)).elim (rising hp) (falling hp hl)

end TSP
