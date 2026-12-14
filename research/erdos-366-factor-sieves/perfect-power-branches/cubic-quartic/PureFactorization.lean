import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PureCubes

def Powerful (n : ℕ) : Prop :=
  ∀ p, Nat.Prime p → 1 ≤ n.factorization p → 2 ≤ n.factorization p

def OutsideThree (n : ℕ) : Prop :=
  ∀ p, Nat.Prime p → p ≠ 3 → 1 ≤ n.factorization p → 2 ≤ n.factorization p

theorem divides_three_factor_of_both {p m t : ℕ}
    (hp : Nat.Prime p) (h : p ∣ m) (h₂ : p ∣ m*t+3) : p = 3 := by
  have hm : p ∣ m*t := dvd_mul_of_dvd_left h _
  have h3 : p ∣ 3 := (Nat.dvd_add_iff_right hm).mpr h₂
  rcases (Nat.dvd_prime (by decide : Nat.Prime (3:ℕ))).mp h3 with e|e
  · exact (hp.ne_one e).elim
  · exact e

theorem second_factor_3_dvd {m t : ℕ} (h : 3 ∣ m ↔ 3 ∣ t) :
    3 ∣ m*t+3 ↔ 3 ∣ m := by
  constructor
  · intro g
    have d : 3 ∣ m*t := (Nat.dvd_add_iff_left (dvd_refl 3)).mpr g
    exact ((show Nat.Prime 3 by decide).dvd_mul.mp d).elim id h.mpr
  · intro g
    exact Nat.dvd_add (dvd_mul_of_dvd_left g _) (dvd_refl 3)

theorem second_factor_3_mod_9 {m t : ℕ} (hm : 3 ∣ m) (ht : 3 ∣ t) : (m*t+3)%9=3 := by
  obtain ⟨u, rfl⟩ := hm
  obtain ⟨v, rfl⟩ := ht
  have e : 3*u*(3*v)=9*(u*v) := by ring
  rw [e, Nat.add_mod]
  simp

theorem powerful_two_factors (m t : ℕ) (hm : m ≠ 0) (h : 3 ∣ m ↔ 3 ∣ t) :
    Powerful (m*(m*t+3)) ↔ OutsideThree m ∧ OutsideThree (m*t+3) := by
  have hn : m*t+3 ≠ 0 := by omega
  have hmprod : m*(m*t+3) ≠ 0 := mul_ne_zero hm hn
  constructor
  · intro hfull
    constructor
    · intro p hp hp3 hval
      have d₁ : p ∣ m := (hp.dvd_iff_one_le_factorization hm).mpr hval
      have z : (m*t+3).factorization p=0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun d₂ => hp3 (divides_three_factor_of_both hp d₁ d₂))
      have w : (m*(m*t+3)).factorization p=m.factorization p := by
        simp [Nat.factorization_mul hm hn,z]
      exact w ▸ hfull p hp (w.symm ▸ hval)
    · intro p hp hp3 hval
      have d₂ : p ∣ m*t+3 := (hp.dvd_iff_one_le_factorization hn).mpr hval
      have z : m.factorization p=0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun d₁ => hp3 (divides_three_factor_of_both hp d₁ d₂))
      have w : (m*(m*t+3)).factorization p=(m*t+3).factorization p := by
        simp [Nat.factorization_mul hm hn,z]
      exact w ▸ hfull p hp (w.symm ▸ hval)
  · rintro ⟨first,second⟩ p hp hpval
    by_cases e : p=3
    · subst p
      have pp : Nat.Prime 3 := by decide
      have hp3 : 3 ∣ m*(m*t+3) := (pp.dvd_iff_one_le_factorization hmprod).mpr hpval
      have u : 3 ∣ m := (pp.dvd_mul.mp hp3).elim id (second_factor_3_dvd h).mp
      have v : 3 ∣ m*t+3 := (second_factor_3_dvd h).mpr u
      exact (pp.pow_dvd_iff_le_factorization hmprod).mp (by
        rw [pow_two]; exact mul_dvd_mul u v)
    · have he : (m*(m*t+3)).factorization p=m.factorization p+(m*t+3).factorization p := by
        simp [Nat.factorization_mul hm hn]
      by_cases d : p ∣ m
      · have z : (m*t+3).factorization p=0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun v => e (divides_three_factor_of_both hp d v))
        simpa [he,z] using first p hp e (by simpa [he,z] using hpval)
      · have z : m.factorization p=0 := Nat.factorization_eq_zero_of_not_dvd d
        simpa [he,z] using second p hp e (by simpa [he,z] using hpval)

theorem forward_polynomial (m : ℕ) : m*(m*(m+3)+3)+1=(m+1)^3 := by ring

theorem reverse_polynomial (m : ℕ) : (m+3)*((m+3)*m+3)=(m+2)^3+1 := by ring

theorem forward (m : ℕ) (hm : m ≠ 0) :
    Powerful ((m+1)^3-1) ↔ OutsideThree m ∧ OutsideThree (m*(m+3)+3) := by
  have eq : ((m+1)^3-1)=m*(m*(m+3)+3) := by rw [←forward_polynomial]; omega
  rw [eq]
  exact powerful_two_factors m (m+3) hm (Nat.dvd_add_iff_left (dvd_refl 3))

theorem reverse (m : ℕ) :
    Powerful ((m+2)^3+1) ↔ OutsideThree (m+3) ∧ OutsideThree ((m+3)*m+3) := by
  rw [← reverse_polynomial]
  exact powerful_two_factors (m+3) m (by omega) (Nat.dvd_add_iff_left (dvd_refl 3)).symm

#print axioms forward
#print axioms reverse
#print axioms second_factor_3_mod_9
end PureCubes
