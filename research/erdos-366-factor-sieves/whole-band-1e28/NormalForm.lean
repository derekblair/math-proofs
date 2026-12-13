import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Finset
namespace CubeFull

def inA (e : ℕ) : ℕ := e/3 - (if e % 3 = 0 then 0 else 1)
def inB (e : ℕ) : ℕ := if e % 3 = 1 then 1 else 0
def inC (e : ℕ) : ℕ := if e % 3 = 2 then 1 else 0

theorem exponent_split (e : ℕ) (h : e=0 ∨ 3≤e) :
    3*inA e+4*inB e+5*inC e=e := by
  unfold inA inB inC
  have hh : e%3<3 := Nat.mod_lt _ (by decide)
  have dd := Nat.mod_add_div e 3
  by_cases a : e%3=0
  · simp [a]; omega
  · by_cases b : e%3=1
    · have nb : e%3≠2 := by omega
      simp [a,b,nb]
      omega
    · have c : e%3=2 := by omega
      simp [a,b,c]
      omega

def form (S : Finset ℕ) (D : ℕ → ℕ) : ℕ := ∏ p ∈ S, p^(D p)

theorem form_ne_zero (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) (D : ℕ → ℕ) :
    form S D ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (pr p hp).ne_zero)

theorem valuation_form (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) (D : ℕ → ℕ) (q : ℕ) :
    (form S D).factorization q = if q ∈ S then D q else 0 := by
  unfold form
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (pr p hp).ne_zero)]
  by_cases hq : q ∈ S
  · rw [if_pos hq, Finset.sum_eq_single_of_mem q hq]
    · simp [Nat.Prime.factorization_pow (pr q hq)]
    · intro p hp hpq
      simp [Nat.Prime.factorization_pow (pr p hp), hpq, Ne.symm hpq]
  · rw [if_neg hq]
    apply Finset.sum_eq_zero
    intro p hp
    have hh : p≠q := fun h => hq (h ▸ hp)
    simp [Nat.Prime.factorization_pow (pr p hp), hh, Ne.symm hh]

theorem split_cubefull (n : ℕ) (hn : n≠0)
    (full : ∀ p ∈ n.primeFactors, 3≤n.factorization p) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ (∀ p, b.factorization p≤1) ∧ (∀ p, c.factorization p≤1) ∧ b.Coprime c ∧
      n=a^3*b^4*c^5 := by
  let S := n.primeFactors
  have pr : ∀ p∈S,p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let A (p : ℕ) := inA (n.factorization p)
  let B (p : ℕ) := inB (n.factorization p)
  let C (p : ℕ) := inC (n.factorization p)
  let a := form S A
  let b := form S B
  let c := form S C
  refine ⟨a,b,c,Nat.pos_of_ne_zero (form_ne_zero S pr A),Nat.pos_of_ne_zero (form_ne_zero S pr B),Nat.pos_of_ne_zero (form_ne_zero S pr C),?_,?_,?_,?_⟩
  · intro p
    rw [valuation_form S pr B]
    unfold B inB
    split <;> (try split) <;> omega
  · intro p
    rw [valuation_form S pr C]
    unfold C inC
    split <;> (try split) <;> omega
  · by_contra h
    have ⟨p,hp,hb,hc⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have bpos:=hp.factorization_pos_of_dvd (form_ne_zero S pr B) hb
    have cpos:=hp.factorization_pos_of_dvd (form_ne_zero S pr C) hc
    change 0<(form S B).factorization p at bpos
    change 0<(form S C).factorization p at cpos
    rw [valuation_form S pr B] at bpos
    rw [valuation_form S pr C] at cpos
    by_cases hS : p ∈ S
    · by_cases hB : n.factorization p % 3 = 1
      · have hC : n.factorization p % 3 ≠ 2 := by omega
        simp [hS, C, inC, hC] at cpos
      · simp [hS, B, inB, hB] at bpos
    · simp [hS] at bpos
  · change n=(form S A)^3*(form S B)^4*(form S C)^5
    have N : (∏ p∈S, p^(n.factorization p))=n := Nat.factorization_prod_pow_eq_self hn
    rw [← N]
    unfold form
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [← pow_mul, ← pow_add, A,B,C]
    have h := exponent_split (n.factorization p) (Or.inr (full p hp))
    rw [mul_comm (inA _), mul_comm (inB _), mul_comm (inC _), h]

#print axioms exponent_split
#print axioms split_cubefull

theorem build_cubefull (a b c : ℕ) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    ∀ p ∈ (a^3*b^4*c^5).primeFactors, 3 ≤ (a^3*b^4*c^5).factorization p := by
  intro p hp
  have nozero : (a^3*b^4*c^5).factorization p ≠ 0 := by
    apply Finsupp.mem_support_iff.mp
    simpa [Nat.support_factorization] using hp
  have eq : (a^3*b^4*c^5).factorization p =
      3*a.factorization p+4*b.factorization p+5*c.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) (pow_ne_zero _ hc),
      Nat.factorization_mul (pow_ne_zero _ ha) (pow_ne_zero _ hb)]
    simp [Nat.factorization_pow, nsmul_eq_mul]
  rw [eq] at nozero ⊢
  by_cases hA : a.factorization p=0 <;> by_cases hB : b.factorization p=0 <;>
    by_cases hC : c.factorization p=0 <;> omega

theorem even_dvd_eight (n : ℕ) (hn : n≠0)
    (full : ∀ p ∈ n.primeFactors, 3 ≤ n.factorization p) (h : 2∣n) : 8∣n := by
  have m : 2∈n.primeFactors := by simp [Nat.mem_primeFactors, Nat.prime_two, h, hn]
  have v := full 2 m
  change 2^3∣n
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).2 v

#print axioms build_cubefull
#print axioms even_dvd_eight

theorem consecutive_residue_filter (n : ℕ) (hn : 0<n)
    (hf : ∀ p ∈ n.primeFactors, 3≤n.factorization p)
    (hg : ∀ p ∈ (n+1).primeFactors, 3≤(n+1).factorization p) :
    (n%8=0 ∧ (n+1)%8=1) ∨ (n%8=7 ∧ (n+1)%8=0) := by
  by_cases he : 2∣n
  · have m := Nat.mod_eq_zero_of_dvd (even_dvd_eight n (by omega) hf he)
    omega
  · have he' : 2∣n+1 := by omega
    have m := Nat.mod_eq_zero_of_dvd (even_dvd_eight (n+1) (by omega) hg he')
    omega

#print axioms consecutive_residue_filter
end CubeFull
