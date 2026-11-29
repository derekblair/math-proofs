import Mathlib

namespace PrimeStickMultinomial
set_option linter.style.haveILetI false

/-- A stick of size p−1 and a component whose size is nonzero mod p
force a binomial factor divisible by p. -/
theorem prime_dvd_stick_pair {p a : ℕ} (prime : p.Prime) (ha : ¬p ∣ a) :
    p ∣ Nat.choose (p - 1 + a) (p - 1) := by
  have hp := prime.pos
  have hr : 0 < a % p := Nat.pos_of_ne_zero (fun h => ha (Nat.dvd_of_mod_eq_zero h))
  have hrp := Nat.mod_lt a hp
  apply (prime.dvd_choose_iff (show p - 1 < p by omega)
    (show p - 1 ≤ p - 1 + a by omega)).mpr
  refine ⟨a % p - 1, by omega, ?_⟩
  have hd := Nat.mod_add_div a p
  have eq : p - 1 + a - (a % p - 1) = p + p * (a / p) := by omega
  rw [eq]
  exact dvd_add (dvd_refl p) (dvd_mul_right p _)

/-- Group the stick and the indicated component first. Their two-block
interleaving count divides the complete interleaving multinomial. -/
theorem stick_pair_dvd_multinomial (p : ℕ) (s : Multiset ℕ) {a : ℕ} (ha : a ∈ s) :
    Nat.choose (p - 1 + a) (p - 1) ∣ ((p - 1) ::ₘ s).multinomial := by
  classical
  calc
    Nat.choose (p - 1 + a) (p - 1) =
        ((p - 1) ::ₘ (a ::ₘ (0 : Multiset ℕ))).multinomial := by
      simp [Multiset.multinomial_cons]
    _ ∣ ((((p - 1) ::ₘ (a ::ₘ (0 : Multiset ℕ))) + s.erase a)).multinomial := by
      rw [Multiset.multinomial_add]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    _ = ((p - 1) ::ₘ s).multinomial := by
      simpa using congrArg
        (fun r : Multiset ℕ => ((p - 1) ::ₘ r).multinomial) (Multiset.cons_erase ha)

/-- Lemma 9 arithmetic: nonvanishing modulo prime p survives only if every
other component has size divisible by p. The local counts are unrestricted. -/
theorem prime_dvd_every_other_size {p : ℕ} (prime : p.Prime) (s : Multiset ℕ)
    (localCount : ℕ)
    (nonzero : (((((p - 1) ::ₘ s).multinomial * localCount : ℕ)) : ZMod p) ≠ 0) :
    ∀ a ∈ s, p ∣ a := by
  intro a ha
  by_contra h
  have hd := dvd_trans (prime_dvd_stick_pair prime h)
    (stick_pair_dvd_multinomial p s ha)
  have hd' := dvd_mul_of_dvd_left hd localCount
  exact nonzero ((ZMod.natCast_eq_zero_iff _ p).2 hd')


/-- For one new p-block, the top and bottom units digits in Lucas's
recurrence are (p−1,0), and the remaining digits are (j,1). -/
theorem lucas_stick_step {p : ℕ} (prime : p.Prime) (j : ℕ) :
    (Nat.choose (p - 1 + p*j) p : ZMod p) = (j : ZMod p) := by
  letI : Fact p.Prime := ⟨prime⟩
  have hlt : p-1 < p := by have := prime.pos; omega
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).2
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p-1+p*j) (k := p) (p := p))
  simpa [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ prime.pos,
    Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.div_self prime.pos] using h

/-- One stick and j components each of exact size p. -/
def stickBlocks (p j : ℕ) : Multiset ℕ := (p-1) ::ₘ Multiset.replicate j p

/-- The interleaving multinomial for a (p−1)-stick and j equal p-blocks
is j! modulo p, with no restriction on j. -/
theorem stickBlocks_mod_factorial {p : ℕ} (prime : p.Prime) (j : ℕ) :
    ((stickBlocks p j).multinomial : ZMod p) = (j.factorial : ZMod p) := by
  induction j with
  | zero => simp [stickBlocks]
  | succ j ih =>
    have h : (stickBlocks p (j+1)).multinomial =
        Nat.choose (p-1+p*(j+1)) p * (stickBlocks p j).multinomial := by
      unfold stickBlocks
      rw [Multiset.replicate_succ, Multiset.cons_swap, Multiset.multinomial_cons,
        Multiset.sum_cons, Multiset.sum_replicate]
      simp only [nsmul_eq_mul, Nat.cast_id]
      congr 2
      ring
    rw [h, Nat.cast_mul, lucas_stick_step prime, ih, Nat.factorial_succ, Nat.cast_mul]


theorem multinomial_times_factorials (s : Multiset ℕ) :
    s.multinomial * (s.map Nat.factorial).prod = s.sum.factorial := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.multinomial_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.sum_cons]
    calc
      ((a + s.sum).choose a * s.multinomial) *
          (a.factorial * (s.map Nat.factorial).prod) =
        ((a + s.sum).choose a * a.factorial) *
          (s.multinomial * (s.map Nat.factorial).prod) := by ac_rfl
      _ = (a + s.sum).factorial := by
        rw [ih]
        simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a s.sum)

theorem stickBlocks_exact_factorial_ratio (p j : ℕ) :
    (stickBlocks p j).multinomial =
      (p-1 + j*p).factorial / ((p-1).factorial * p.factorial^j) := by
  have eq := multinomial_times_factorials (stickBlocks p j)
  unfold stickBlocks at eq
  simp only [Multiset.map_cons, Multiset.map_replicate, Multiset.prod_cons,
    Multiset.prod_replicate, Multiset.sum_cons, Multiset.sum_replicate, nsmul_eq_mul,
    Nat.cast_id] at eq
  exact (Nat.div_eq_of_eq_mul_left (by positivity) eq.symm).symm

theorem factorial_ratio_mod_prime {p : ℕ} (prime : p.Prime) (j : ℕ) :
    (((p-1 + j*p).factorial / ((p-1).factorial * p.factorial^j)) : ZMod p) =
      (j.factorial : ZMod p) := by
  rw [← stickBlocks_exact_factorial_ratio]
  exact stickBlocks_mod_factorial prime j

#print axioms factorial_ratio_mod_prime
#print axioms stickBlocks_mod_factorial
#print axioms prime_dvd_stick_pair
#print axioms stick_pair_dvd_multinomial
#print axioms prime_dvd_every_other_size
end PrimeStickMultinomial
