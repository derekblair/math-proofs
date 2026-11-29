import PureFactorization
import NormalForm

open scoped BigOperators
open Finset
namespace PureCubes

theorem off_three_mul_pow (n j : ℕ) (hn : n ≠ 0) :
    OutsideThree (3^j*n) ↔ OutsideThree n := by
  have eq (p : ℕ) (p3 : p ≠ 3) : (3^j*n).factorization p = n.factorization p := by
    simp [Nat.factorization_mul (pow_ne_zero j (by decide : (3 : ℕ) ≠ 0)) hn,
      Nat.Prime.factorization_pow (show Nat.Prime 3 by decide), p3, Ne.symm p3]
  constructor <;> intro h p hp hp3 hv
  · exact eq p hp3 ▸ h p hp hp3 ((eq p hp3).symm ▸ hv)
  · simpa [eq p hp3] using h p hp hp3 (by simpa [eq p hp3] using hv)

theorem outside_eq_full {n : ℕ} (h : ¬3 ∣ n) :
    OutsideThree n ↔ Powerful n := by
  constructor
  · intro o p hp e
    by_cases p3 : p=3
    · subst p
      rw [Nat.factorization_eq_zero_of_not_dvd h] at e
      omega
    · exact o p hp p3 e
  · exact fun o p pm _ h => o p pm h

theorem strip_second_factor (m t : ℕ) (h : 3 ∣ m ↔ 3 ∣ t) :
    OutsideThree (m*t+3) ↔ Powerful (if 3 ∣ m then (m*t+3)/3 else m*t+3) := by
  by_cases d : 3 ∣ m
  · rw [if_pos d]
    have q3 := (second_factor_3_dvd h).mpr d
    have eq : 3*((m*t+3)/3)=m*t+3 := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel q3
    have nh : ¬3∣(m*t+3)/3 := by
      intro dv
      have w : 9∣m*t+3 := by
        rw [←eq]
        exact mul_dvd_mul (dvd_refl 3) dv
      have f := Nat.mod_eq_zero_of_dvd w
      rw [second_factor_3_mod_9 d (h.mp d)] at f
      omega
    have z : (m*t+3)/3 ≠ 0 := by
      intro c
      rw [c, mul_zero] at eq
      omega
    have e := off_three_mul_pow ((m*t+3)/3) 1 z
    rw [pow_one,eq] at e
    exact e.trans (outside_eq_full nh)
  · rw [if_neg d]
    exact outside_eq_full (fun q => d ((second_factor_3_dvd h).mp q))

def dua (e : ℕ) := e/2 - e%2

def dub (e : ℕ) := e%2

theorem split_two (e : ℕ) (h : e=0 ∨ 2≤e) :
    dua e*2+dub e*3=e := by
  have h0 := Nat.mod_add_div e 2
  have h1 := Nat.mod_lt e (by decide : 0 < 2)
  unfold dua dub
  omega

theorem split_almost (n : ℕ) (hn : n ≠ 0) (ha : OutsideThree n) :
    ∃ j u v : ℕ, 0<u ∧ 0<v ∧ (¬3∣u) ∧ (¬3∣v) ∧
      (∀ p, v.factorization p≤1) ∧ n=3^j*u^2*v^3 := by
  let S := n.primeFactors.erase 3
  have prime' : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  let U (p : ℕ) := dua (n.factorization p)
  let V (p : ℕ) := dub (n.factorization p)
  let u := CubeFull.form S U
  let v := CubeFull.form S V
  have hu : u≠0 := CubeFull.form_ne_zero S prime' U
  have hv : v≠0 := CubeFull.form_ne_zero S prime' V
  have not3 : 3∉S := Finset.notMem_erase _ _
  refine ⟨n.factorization 3,u,v,Nat.pos_of_ne_zero hu,Nat.pos_of_ne_zero hv,?_,?_,?_,?_⟩
  · intro g
    have hh := (show Nat.Prime 3 by decide).factorization_pos_of_dvd hu g
    change 0 < (CubeFull.form S U).factorization 3 at hh
    rw [CubeFull.valuation_form S prime' U, if_neg not3] at hh
    omega
  · intro g
    have hh := (show Nat.Prime 3 by decide).factorization_pos_of_dvd hv g
    change 0 < (CubeFull.form S V).factorization 3 at hh
    rw [CubeFull.valuation_form S prime' V, if_neg not3] at hh
    omega
  · intro p
    change (CubeFull.form S V).factorization p ≤ 1
    rw [CubeFull.valuation_form S prime' V]
    split
    · unfold V dub; omega
    · omega
  · have eq (p : ℕ) : (u^2*v^3).factorization p = 2*u.factorization p+3*v.factorization p := by
      simp [Nat.factorization_mul (pow_ne_zero _ hu) (pow_ne_zero _ hv), Nat.factorization_pow, nsmul_eq_mul]
    have hpow : (3^n.factorization 3 : ℕ)≠0 := pow_ne_zero _ (by decide)
    have nz : u^2*v^3 ≠ 0 := mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)
    have nf : 3^n.factorization 3*u^2*v^3 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero hpow (pow_ne_zero _ hu)) (pow_ne_zero _ hv)
    apply Nat.factorization_inj hn nf
    ext p
    rw [mul_assoc, Nat.factorization_mul hpow nz, Finsupp.add_apply, eq, Nat.Prime.factorization_pow (show Nat.Prime 3 by decide)]
    change n.factorization p = (Finsupp.single 3 (n.factorization 3)) p +
      (2*(CubeFull.form S U).factorization p+3*(CubeFull.form S V).factorization p)
    rw [CubeFull.valuation_form S prime' U, CubeFull.valuation_form S prime' V]
    by_cases hp3 : p=3
    · subst p
      simp [not3]
    · have np3 : 3 ≠ p := Ne.symm hp3
      simp only [Finsupp.single_apply, np3, if_false]
      by_cases hS : p∈S
      · simp only [hS, if_true, zero_add, U, V]
        have hp := prime' p hS
        have hn' : 1≤n.factorization p := by
          exact (hp.dvd_iff_one_le_factorization hn).mp
            (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hS).2)
        have hs := split_two (n.factorization p) (Or.inr (ha p hp hp3 hn'))
        omega
      · simp only [hS, if_false, mul_zero, add_zero]
        apply (Nat.factorization_eq_zero_iff n p).mpr
        by_cases pp : p.Prime
        · right;left;intro hpn
          apply hS
          exact Finset.mem_erase.mpr ⟨hp3, Nat.mem_primeFactors.mpr ⟨pp,hpn,hn⟩⟩
        · exact Or.inl pp

#print axioms off_three_mul_pow
#print axioms outside_eq_full
#print axioms strip_second_factor
#print axioms split_almost
end PureCubes
