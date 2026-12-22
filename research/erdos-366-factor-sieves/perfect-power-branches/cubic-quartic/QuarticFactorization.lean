import PureFactorization
import Mathlib.Tactic.Ring
namespace PureCubes

def OutsideTwo (n : ℕ) : Prop :=
  ∀ p, Nat.Prime p → p ≠ 2 → (n.factorization p=0 ∨ 2 ≤ n.factorization p)

private theorem shared_eq_two {p s : ℕ} (hp : Nat.Prime p) (h : p ∣ s) (j : p ∣ s+2) : p=2 := by
  have d : p∣2 := (Nat.dvd_add_iff_right h).mpr j
  rcases (Nat.dvd_prime Nat.prime_two).mp d with e|e
  · exact (hp.ne_one e).elim
  · exact e

private theorem valuation_add {x y z p : ℕ} (hx : x≠0) (hy : y≠0) (hz : z≠0) :
    (x*y*z).factorization p = x.factorization p+y.factorization p+z.factorization p := by
  simp [Nat.factorization_mul hx hy, Nat.factorization_mul (mul_ne_zero hx hy) hz]

private theorem predicate_sum (a b c : ℕ)
    (ab : a ≠ 0 → b = 0) (ac : a ≠ 0 → c = 0) (bc : b ≠ 0 → c = 0) :
    (a+b+c=0 ∨ 2≤a+b+c) ↔ ((a=0 ∨ 2≤a) ∧ (b=0 ∨ 2≤b) ∧ (c=0 ∨ 2≤c)) := by
  by_cases h1 : a=0
  · by_cases h2 : b=0
    · simp [h1,h2]
    · simp [h1,bc h2]
  · simp [ab h1,ac h1]

theorem quartic_three_factors (x : ℕ) (hx : x≠0) :
    Powerful (x*(x+2)*(x*(x+2)+2)) ↔
    OutsideTwo x ∧ OutsideTwo (x+2) ∧ OutsideTwo (x*(x+2)+2) := by
  let y := x+2
  let z := x*y+2
  have hy : y≠0 := by dsimp [y];omega
  have hz : z≠0 := by dsimp [z];omega
  have e (p : ℕ) := valuation_add (p:=p) hx hy hz
  have sum_eq (p : ℕ) (hp : p.Prime) (hp2 : p≠2) :
      ((x*y*z).factorization p=0 ∨ 2 ≤ (x*y*z).factorization p) ↔
      (x.factorization p=0 ∨ 2≤x.factorization p) ∧
        (y.factorization p=0 ∨ 2≤y.factorization p) ∧
        (z.factorization p=0 ∨ 2≤z.factorization p) := by
    rw [e]
    apply predicate_sum
    · intro q
      have hpx : p∣x := (hp.dvd_iff_one_le_factorization hx).mpr (by omega)
      exact Nat.factorization_eq_zero_of_not_dvd (fun hpy => hp2 (shared_eq_two hp hpx hpy))
    · intro q
      have hpx : p∣x := (hp.dvd_iff_one_le_factorization hx).mpr (by omega)
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun hpz => hp2 (shared_eq_two hp (dvd_mul_of_dvd_left hpx y) hpz))
    · intro q
      have hpy : p∣y := (hp.dvd_iff_one_le_factorization hy).mpr (by omega)
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun hpz => hp2 (shared_eq_two hp (dvd_mul_of_dvd_right hpy x) hpz))
  have atTwo : 1 ≤ (x*y*z).factorization 2 → 2 ≤ (x*y*z).factorization 2 := by
    intro p
    have nn := mul_ne_zero (mul_ne_zero hx hy) hz
    have d := (Nat.prime_two.dvd_iff_one_le_factorization nn).mpr p
    have ey : 2∣x ↔ 2∣y := Nat.dvd_add_iff_left (dvd_refl 2)
    have ez : 2∣z → 2∣x := by
      intro a
      have b : 2∣x*y := (Nat.dvd_add_iff_left (dvd_refl 2)).mpr a
      exact (Nat.prime_two.dvd_mul.mp b).elim id ey.mpr
    have m : 2∣x := ((Nat.prime_two.dvd_mul.mp d).elim
      (fun a => (Nat.prime_two.dvd_mul.mp a).elim id ey.mpr) ez)
    apply (Nat.prime_two.pow_dvd_iff_le_factorization nn).mp
    rw [pow_two]
    exact dvd_mul_of_dvd_left (mul_dvd_mul m (ey.mp m)) z
  change Powerful (x*y*z) ↔ OutsideTwo x ∧ OutsideTwo y ∧ OutsideTwo z
  constructor
  · intro f
    have fc (p : ℕ) (hp : p.Prime) (p2 : p≠2) := by
      apply (sum_eq p hp p2).mp
      by_cases q : (x*y*z).factorization p=0
      · exact Or.inl q
      · exact Or.inr (f p hp (by omega))
    exact ⟨fun p hp p2 => (fc p hp p2).1, fun p hp p2 => (fc p hp p2).2.1,
      fun p hp p2 => (fc p hp p2).2.2⟩
  · rintro ⟨f,g,h⟩ p hp dv
    by_cases p2 : p=2
    · subst p; exact atTwo dv
    · rcases (sum_eq p hp p2).mpr ⟨f p hp p2,g p hp p2,h p hp p2⟩ with z|z <;> omega

theorem fourth_polynomial (m : ℕ) : m*(m+2)*(m*(m+2)+2)+1=(m+1)^4 := by ring

theorem quartic_forward (m : ℕ) (hm : m≠0) :
    Powerful ((m+1)^4-1) ↔ OutsideTwo m ∧ OutsideTwo (m+2) ∧ OutsideTwo (m*(m+2)+2) := by
  rw [← fourth_polynomial]
  simpa using quartic_three_factors m hm

theorem odd_base_quadratic_two_exact (m : ℕ) : ((2*m+1)^2+1)%4=2 := by
  have h : (2*m+1)^2+1=4*(m*m+m)+2 := by ring
  rw [h, Nat.add_mod]
  simp

#print axioms quartic_forward
#print axioms odd_base_quadratic_two_exact
end PureCubes
