import MathProofs.Erdos940.LocalProduct
import MathProofs.Erdos940.SmallPrimeLift
import MathProofs.Erdos940.LargePrimeLift
import Mathlib.Data.ZMod.QuotientRing

open scoped BigOperators
open Finset

namespace Erdos940

/-! ### CRT factorization of `solCount`, telescoping tail bound, and global box counting -/

theorem solCount_one (r : ℕ) (d : Fin r → ℕ) (a : ℕ) : solCount r d a 1 = 1 := by
  unfold solCount
  have hall : (Finset.univ.filter fun x : Fin r → Fin 1 =>
      (∑ j, d j * (x j).val ^ r) ≡ a [MOD 1]) = Finset.univ := by
    ext x
    simp [Nat.modEq_one]
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, one_pow]

theorem solCount_mul_of_coprime (r : ℕ) (d : Fin r → ℕ) (a : ℕ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    solCount r d a (m * n) = solCount r d a m * solCount r d a n := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [solCount_eq_zmod, solCount_eq_zmod, solCount_eq_zmod, ← Finset.card_product]
  let crt : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  let e : (Fin r → ZMod (m * n)) ≃ (Fin r → ZMod m) × (Fin r → ZMod n) :=
    { toFun := fun x => (fun j => (crt (x j)).1, fun j => (crt (x j)).2)
      invFun := fun p j => crt.symm (p.1 j, p.2 j)
      left_inv := fun x => by
        funext j
        exact crt.symm_apply_apply (x j)
      right_inv := fun p => by
        ext j <;> simp [crt.apply_symm_apply] }
  have hcrt_eval : ∀ x : Fin r → ZMod (m * n),
      crt (∑ j, (d j : ZMod (m * n)) * x j ^ r) =
        (∑ j, (d j : ZMod m) * (e x).1 j ^ r, ∑ j, (d j : ZMod n) * (e x).2 j ^ r) := by
    intro x
    have hpow1 : ∀ z : ZMod m × ZMod n, (z ^ r).1 = z.1 ^ r := fun z =>
      map_pow (RingHom.fst (ZMod m) (ZMod n)) z r
    have hpow2 : ∀ z : ZMod m × ZMod n, (z ^ r).2 = z.2 ^ r := fun z =>
      map_pow (RingHom.snd (ZMod m) (ZMod n)) z r
    rw [map_sum]
    ext
    · simp only [Prod.fst_sum, map_mul, map_pow, map_natCast, Prod.fst_mul, Prod.fst_natCast,
        hpow1, e, Equiv.coe_fn_mk]
    · simp only [Prod.snd_sum, map_mul, map_pow, map_natCast, Prod.snd_mul, Prod.snd_natCast,
        hpow2, e, Equiv.coe_fn_mk]
  have hcrt_a : crt (a : ZMod (m * n)) = ((a : ZMod m), (a : ZMod n)) := by
    rw [map_natCast]; rfl
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    have hpair : crt (∑ j, (d j : ZMod (m * n)) * x j ^ r) = crt (a : ZMod (m * n)) :=
      congrArg crt hx
    rw [hcrt_eval, hcrt_a, Prod.mk.injEq] at hpair
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpair.1⟩,
      mem_filter.mpr ⟨mem_univ _, hpair.2⟩⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    simp only [mem_filter, mem_univ, true_and] at hp1 hp2
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [mem_filter, mem_univ, true_and]
    apply crt.injective
    rw [hcrt_eval, e.apply_symm_apply, hcrt_a, hp1, hp2]

theorem solCount_prod_prime_powers (r : ℕ) (d : Fin r → ℕ) (a : ℕ)
    (S : Finset ℕ) (e : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime) :
    solCount r d a (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, solCount r d a (p ^ e p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [solCount_one]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self _ _)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ S, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hpS (h ▸ hq)
      exact ((Nat.coprime_primes hp (hS' q hq)).2 hne).pow _ _
    have hpos1 : 0 < p ^ e p := Nat.pow_pos hp.pos
    have hpos2 : 0 < ∏ q ∈ S, q ^ e q :=
      Finset.prod_pos fun q hq => Nat.pow_pos (hS' q hq).pos
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
      solCount_mul_of_coprime r d a hpos1 hpos2 hcop, ih hS']

theorem solCount_eq_prod_primeFactors (r : ℕ) (d : Fin r → ℕ) (a : ℕ) {M : ℕ} (hM : 0 < M) :
    solCount r d a M = ∏ p ∈ M.primeFactors, solCount r d a (p ^ M.factorization p) := by
  have hprod : (∏ p ∈ M.primeFactors, p ^ M.factorization p) = M := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hM.ne'
  conv_lhs => rw [← hprod]
  exact solCount_prod_prime_powers r d a M.primeFactors M.factorization
    (fun p hp => Nat.prime_of_mem_primeFactors hp)

/-- Elementary comparison bound `1 / (n * √n) ≤ 2 * (1 / √(n - 1) - 1 / √n)` for `n ≥ 2`. -/
theorem inv_mul_sqrt_le_two_diff {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / ((n : ℝ) * Real.sqrt n) ≤
      2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt n) := by
  set u := Real.sqrt ((n - 1 : ℕ) : ℝ)
  set v := Real.sqrt (n : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n - 1))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hu_le_v : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
  have hu_sq : u ^ 2 = ((n - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hv_sq : v ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hdiff_sq : v ^ 2 - u ^ 2 = 1 := by
    rw [hv_sq, hu_sq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hvu_pos : 0 < v + u := add_pos hv_pos hu_pos
  have hrhs : 2 * (1 / u - 1 / v) = 2 / (u * v * (v + u)) := by
    have hnum : (v - u) * (v + u) = 1 := by linarith
    field_simp [hu_pos.ne', hv_pos.ne', hvu_pos.ne']
    linarith
  rw [hrhs, ← hv_sq]
  rw [div_le_div_iff₀ (mul_pos (pow_pos hv_pos 2) hv_pos) (mul_pos (mul_pos hu_pos hv_pos) hvu_pos)]
  have hle : u * (v + u) ≤ 2 * v ^ 2 := by nlinarith
  nlinarith

/-- Telescoping tail sum: for any `P ≥ 1` and finite set `S` of naturals `> P`,
`∑ p ∈ S, 1 / (p * √p) ≤ 2 / √P`. -/
theorem sum_inv_mul_sqrt_tail {P : ℕ} (hP : 1 ≤ P) (S : Finset ℕ) (hS : ∀ p ∈ S, P < p) :
    (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * Real.sqrt p)) ≤ 2 / Real.sqrt P := by
  let N := max P (S.sup id)
  have hPN : P ≤ N := le_max_left _ _
  have hsub : S ⊆ Finset.Icc (P + 1) N := by
    intro p hp
    refine mem_Icc.mpr ⟨hS p hp, le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)⟩
  have htele : ∀ k : ℕ,
      (∑ n ∈ Finset.Icc (P + 1) (P + k),
        (2 : ℝ) * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt n)) =
      2 * (1 / Real.sqrt P - 1 / Real.sqrt ((P + k : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hsplit : Finset.Icc (P + 1) (P + (k + 1)) =
          insert (P + k + 1) (Finset.Icc (P + 1) (P + k)) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      have hnotmem : P + k + 1 ∉ Finset.Icc (P + 1) (P + k) := by
        simp only [mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, ih]
      have hsub1 : P + k + 1 - 1 = P + k := by omega
      rw [hsub1, Nat.add_assoc P k 1]
      ring
  have h1 : (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * Real.sqrt p)) ≤
      ∑ n ∈ Finset.Icc (P + 1) N, (1 : ℝ) / ((n : ℝ) * Real.sqrt n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 : (∑ n ∈ Finset.Icc (P + 1) N, (1 : ℝ) / ((n : ℝ) * Real.sqrt n)) ≤
      ∑ n ∈ Finset.Icc (P + 1) N,
        (2 : ℝ) * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt n) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn2 : 2 ≤ n := by have := (mem_Icc.mp hn).1; omega
    exact inv_mul_sqrt_le_two_diff hn2
  have h3 : (∑ n ∈ Finset.Icc (P + 1) N,
      (2 : ℝ) * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt n)) =
      2 * (1 / Real.sqrt P - 1 / Real.sqrt N) := by
    have hN_eq : P + (N - P) = N := Nat.add_sub_cancel' hPN
    conv_lhs => rw [← hN_eq]
    simpa [hN_eq] using htele (N - P)
  have h4 : 2 * (1 / Real.sqrt P - 1 / Real.sqrt N) ≤ 2 / Real.sqrt P := by
    have hnonneg : 0 ≤ 1 / Real.sqrt N := by positivity
    rw [mul_sub, mul_one_div]
    linarith
  exact (h1.trans h2).trans (h3.le.trans h4)

/-- Uniform local-density constant `c'_r > 0` for the finite coefficient family. -/
noncomputable def localDensityConst (r : ℕ) : ℝ :=
  (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ maxBadPrimes r / ((smallModulus r : ℝ) ^ (r - 1))

theorem localDensityConst_pos (r : ℕ) : 0 < localDensityConst r := by
  unfold localDensityConst
  have hQ : (0 : ℝ) < (smallModulus r : ℝ) := Nat.cast_pos.mpr (smallModulus_pos r)
  positivity

/-- Uniform local-density lower bound: for any `M ≥ 1` and `a : ℕ` satisfying either
`(4 ≤ r ∧ a.Coprime M)` or `5 ≤ r`, the vector `d = coeffVec r ⟨a % Q, _⟩` achieves
`localDensityConst r ≤ solCount r d a M / M^(r - 1)`. -/
theorem uniform_solCount_lower {r a M : ℕ} (hM : 1 ≤ M)
    (hcond : (4 ≤ r ∧ a.Coprime M) ∨ 5 ≤ r) :
    let A : Fin (smallModulus r) := ⟨a % smallModulus r, Nat.mod_lt _ (smallModulus_pos r)⟩
    localDensityConst r ≤ (solCount r (coeffVec r A) a M : ℝ) / ((M : ℝ) ^ (r - 1)) := by
  classical
  have hr4 : 4 ≤ r := by rcases hcond with ⟨h4, _⟩ | h5 <;> omega
  have hr2 : 2 ≤ r := by omega
  let A : Fin (smallModulus r) := ⟨a % smallModulus r, Nat.mod_lt _ (smallModulus_pos r)⟩
  let d : Fin r → ℕ := coeffVec r A
  -- Express solCount / M^(r-1) as a product over M.primeFactors
  have hM_prod : (M : ℝ) ^ (r - 1) =
      ∏ p ∈ M.primeFactors, ((p ^ M.factorization p : ℕ) : ℝ) ^ (r - 1) := by
    have hnat : (∏ p ∈ M.primeFactors, p ^ M.factorization p) = M := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self (by omega : M ≠ 0)
    conv_lhs => rw [← hnat]
    rw [Nat.cast_prod, ← Finset.prod_pow]
  have hsol_prod : (solCount r d a M : ℝ) =
      ∏ p ∈ M.primeFactors, (solCount r d a (p ^ M.factorization p) : ℝ) := by
    rw [← Nat.cast_prod, solCount_eq_prod_primeFactors r d a (by omega)]
  let ratio (p : ℕ) : ℝ :=
    (solCount r d a (p ^ M.factorization p) : ℝ) / (((p ^ M.factorization p : ℕ) : ℝ) ^ (r - 1))
  have hratio_prod : (solCount r d a M : ℝ) / ((M : ℝ) ^ (r - 1)) =
      ∏ p ∈ M.primeFactors, ratio p := by
    rw [hsol_prod, hM_prod, ← Finset.prod_div_distrib]
  -- Partition M.primeFactors into small, bad large, and good large primes
  let S_small := M.primeFactors.filter fun p => p ≤ primeCutoff r
  let S_large := M.primeFactors.filter fun p => primeCutoff r < p
  let S_bad := S_large.filter fun p => ∃ j : Fin r, p ∣ d j
  let S_good := S_large.filter fun p => ∀ j : Fin r, ¬ p ∣ d j
  have hpart1 : (∏ p ∈ M.primeFactors, ratio p) =
      (∏ p ∈ S_small, ratio p) * (∏ p ∈ S_large, ratio p) := by
    have hnot : (M.primeFactors.filter fun p => ¬ p ≤ primeCutoff r) = S_large := by
      ext p; simp only [S_large, mem_filter, not_le]
    rw [← hnot, Finset.prod_filter_mul_prod_filter_not]
  have hpart2 : (∏ p ∈ S_large, ratio p) =
      (∏ p ∈ S_bad, ratio p) * (∏ p ∈ S_good, ratio p) := by
    have hnot : (S_large.filter fun p => ¬ ∃ j : Fin r, p ∣ d j) = S_good := by
      ext p; simp only [S_good, mem_filter, not_exists]
    rw [← hnot, Finset.prod_filter_mul_prod_filter_not]
  -- Helper: prime factor properties
  have hpf_info : ∀ p ∈ M.primeFactors,
      p.Prime ∧ 1 ≤ M.factorization p ∧ ((4 ≤ r ∧ ¬ p ∣ a) ∨ 5 ≤ r) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hfac : 1 ≤ M.factorization p := by
      have hne : M.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp
      omega
    refine ⟨hprime, hfac, ?_⟩
    rcases hcond with ⟨h4, hcop⟩ | h5
    · left
      refine ⟨h4, fun hpa => ?_⟩
      exact hprime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hdvd)
    · exact Or.inr h5
  -- 1. Small primes lower bound: ∏_{p ∈ S_small} ratio p ≥ 1 / Q^(r - 1)
  have hsmall_bound : (1 : ℝ) / ((smallModulus r : ℝ) ^ (r - 1)) ≤ ∏ p ∈ S_small, ratio p := by
    have hsub : S_small ⊆ smallPrimes r := by
      intro p hp
      have hp1 := (mem_filter.mp hp).1
      have hp2 := (mem_filter.mp hp).2
      exact mem_smallPrimes.mpr ⟨Nat.prime_of_mem_primeFactors hp1, hp2⟩
    have hQ_eq : (1 : ℝ) / ((smallModulus r : ℝ) ^ (r - 1)) =
        ∏ p ∈ smallPrimes r, (1 : ℝ) / (((p ^ liftExp r p : ℕ) : ℝ) ^ (r - 1)) := by
      unfold smallModulus
      rw [Nat.cast_prod, ← Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hQ_eq]
    have hstep1 : (∏ p ∈ smallPrimes r, (1 : ℝ) / (((p ^ liftExp r p : ℕ) : ℝ) ^ (r - 1))) ≤
        ∏ p ∈ S_small, (1 : ℝ) / (((p ^ liftExp r p : ℕ) : ℝ) ^ (r - 1)) := by
      rw [← Finset.prod_sdiff hsub]
      have hother_le1 : (∏ p ∈ smallPrimes r \ S_small,
          (1 : ℝ) / (((p ^ liftExp r p : ℕ) : ℝ) ^ (r - 1))) ≤ 1 := by
        conv_rhs => rw [← Finset.prod_const_one (s := smallPrimes r \ S_small)]
        refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
        have hp' : p.Prime := (mem_smallPrimes.mp (mem_sdiff.mp hp).1).1
        have hge1 : (1 : ℝ) ≤ (((p ^ liftExp r p : ℕ) : ℝ) ^ (r - 1)) := by
          have : 1 ≤ (p ^ liftExp r p) ^ (r - 1) := Nat.one_le_pow _ _ (Nat.pow_pos hp'.pos)
          exact_mod_cast this
        exact div_le_one_of_le₀ hge1 (by positivity)
      have hnonneg : 0 ≤ ∏ p ∈ S_small, (1 : ℝ) / (((p ^ liftExp r p : ℕ) : ℝ) ^ (r - 1)) :=
        Finset.prod_nonneg fun _ _ => by positivity
      calc
        _ = (∏ p ∈ smallPrimes r \ S_small, (1 : ℝ) / (((p ^ liftExp r p : ℕ) : ℝ) ^ (r - 1))) *
            (∏ p ∈ S_small, (1 : ℝ) / (((p ^ liftExp r p : ℕ) : ℝ) ^ (r - 1))) := rfl
        _ ≤ 1 * (∏ p ∈ S_small, (1 : ℝ) / (((p ^ liftExp r p : ℕ) : ℝ) ^ (r - 1))) :=
            mul_le_mul_of_nonneg_right hother_le1 hnonneg
        _ = _ := one_mul _
    have hstep2 : (∏ p ∈ S_small, (1 : ℝ) / (((p ^ liftExp r p : ℕ) : ℝ) ^ (r - 1))) ≤
        ∏ p ∈ S_small, ratio p := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      have hpf := hpf_info p (mem_filter.mp hp).1
      have hps : p ∈ smallPrimes r := hsub hp
      have hsum_A : (∑ j : Fin r, d j) ≡ A.val [MOD p ^ liftExp r p] := sum_coeffVec_modEq hr2 A hps
      have hAa : A.val ≡ a [MOD p ^ liftExp r p] :=
        (Nat.mod_modEq a (smallModulus r)).of_dvd (pow_liftExp_dvd_smallModulus hps)
      have hnat := small_prime_solCount_lower hr2 hpf.1 hpf.2.1
        (coeffVec_zero_coprime hr2 A hps) (hsum_A.trans hAa)
      have hreal : ((p : ℝ) ^ (M.factorization p * (r - 1))) ≤
          (solCount r d a (p ^ M.factorization p) : ℝ) * ((p : ℝ) ^ (liftExp r p * (r - 1))) := by
        exact_mod_cast hnat
      have hden1 : (0 : ℝ) < (((p ^ liftExp r p : ℕ) : ℝ) ^ (r - 1)) := by
        have := hpf.1.pos; positivity
      have hden2 : (0 : ℝ) < (((p ^ M.factorization p : ℕ) : ℝ) ^ (r - 1)) := by
        have := hpf.1.pos; positivity
      unfold ratio
      rw [div_le_div_iff₀ hden1 hden2, one_mul]
      simpa [Nat.cast_pow, ← pow_mul] using hreal
    exact hstep1.trans hstep2
  -- 2. Bad large primes lower bound: ∏_{p ∈ S_bad} ratio p ≥ (1 / 2) ^ maxBadPrimes r
  have hbad_bound : (1 / 2 : ℝ) ^ maxBadPrimes r ≤ ∏ p ∈ S_bad, ratio p := by
    have hsub : S_bad ⊆ badLargePrimes r A := by
      intro p hp
      have hpL := (mem_filter.mp hp).1
      have hex := (mem_filter.mp hp).2
      have hpf := (mem_filter.mp hpL).1
      have hgt := (mem_filter.mp hpL).2
      exact mem_badLargePrimes.mpr ⟨Nat.prime_of_mem_primeFactors hpf, hgt, hex⟩
    have hcard : S_bad.card ≤ maxBadPrimes r :=
      (Finset.card_le_card hsub).trans (badLargePrimes_card_le r A)
    have hpow_le : (1 / 2 : ℝ) ^ maxBadPrimes r ≤ (1 / 2 : ℝ) ^ S_bad.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    have hprod_ge : (1 / 2 : ℝ) ^ S_bad.card ≤ ∏ p ∈ S_bad, ratio p := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
      have hpL := (mem_filter.mp hp).1
      have hpf := hpf_info p (mem_filter.mp hpL).1
      have hgt := (mem_filter.mp hpL).2
      have hdisj : ∀ i j : Fin r, p ∣ d i → p ∣ d j → i = j :=
        fun _ _ hi hj => coeffVec_large_prime_disjoint r A hpf.1 hgt hi hj
      have h := large_bad_prime_lower hpf.1 hgt hpf.2.1 hdisj hpf.2.2
      simpa [ratio, Nat.cast_pow] using h
    exact hpow_le.trans hprod_ge
  -- 3. Good large primes lower bound: ∏_{p ∈ S_good} ratio p ≥ 3 / 4
  --    via LocalObstruction.product_lower on ℚ + telescoping tail bound on ℝ!
  have hgood_bound : (3 / 4 : ℝ) ≤ ∏ p ∈ S_good, ratio p := by
    let ratioQ (p : ℕ) : ℚ :=
      (solCount r d a (p ^ M.factorization p) : ℚ) / (((p ^ M.factorization p : ℕ) : ℚ) ^ (r - 1))
    let δ (p : ℕ) : ℚ := max 0 (1 - ratioQ p)
    have hδ_nn : ∀ p ∈ S_good, (0 : ℚ) ≤ δ p := fun _ _ => le_max_left _ _
    have hδ_le1 : ∀ p ∈ S_good, δ p ≤ 1 := by
      intro p _
      refine max_le (by norm_num) ?_
      have hr_nn : (0 : ℚ) ≤ ratioQ p := by unfold ratioQ; positivity
      linarith
    have hprodQ := LocalObstruction.product_lower S_good δ hδ_nn hδ_le1
    have hprodQ_le : (∏ p ∈ S_good, (1 - δ p)) ≤ ∏ p ∈ S_good, ratioQ p := by
      refine Finset.prod_le_prod₀ (fun p hp => sub_nonneg.mpr (hδ_le1 p hp)) fun p _ => ?_
      unfold δ
      have : 1 - ratioQ p ≤ max 0 (1 - ratioQ p) := le_max_right _ _
      linarith
    have hprodR : (1 : ℝ) - ∑ p ∈ S_good, (δ p : ℝ) ≤ ∏ p ∈ S_good, ratio p := by
      have hcast : ((1 - ∑ p ∈ S_good, δ p : ℚ) : ℝ) ≤ ((∏ p ∈ S_good, ratioQ p : ℚ) : ℝ) := by
        exact_mod_cast hprodQ.trans hprodQ_le
      have hratio_cast : ∀ p, (ratioQ p : ℝ) = ratio p := fun p => by
        unfold ratioQ ratio; push_cast; rfl
      simpa [Rat.cast_sub, Rat.cast_sum, Rat.cast_prod, hratio_cast] using hcast
    -- Bound each (δ p : ℝ) by constC r / (p * √p)
    have hδ_bound : ∀ p ∈ S_good, (δ p : ℝ) ≤ (constC r : ℝ) / ((p : ℝ) * Real.sqrt p) := by
      intro p hp
      have hpL := (mem_filter.mp hp).1
      have hgood_p := (mem_filter.mp hp).2
      have hpf := hpf_info p (mem_filter.mp hpL).1
      have hgt := (mem_filter.mp hpL).2
      have h := large_good_prime_lower hpf.1 hgt hpf.2.1 hgood_p hpf.2.2
      have h' : (1 : ℝ) - (constC r : ℝ) / ((p : ℝ) * Real.sqrt p) ≤ ratio p := by
        simpa [ratio, Nat.cast_pow] using h
      have hδ_cast : (δ p : ℝ) = max (0 : ℝ) (1 - ratio p) := by
        unfold δ ratioQ ratio
        push_cast
        rfl
      rw [hδ_cast]
      refine max_le (by positivity) ?_
      linarith
    -- Apply telescoping tail bound
    have hP0_pos : 1 ≤ primeCutoff r := by
      have := lt_primeCutoff r; omega
    have hSgood_gt : ∀ p ∈ S_good, primeCutoff r < p := fun p hp =>
      (mem_filter.mp (mem_filter.mp hp).1).2
    have htail := sum_inv_mul_sqrt_tail hP0_pos S_good hSgood_gt
    have hsum_le : (∑ p ∈ S_good, (δ p : ℝ)) ≤ 1 / 4 := by
      calc
        (∑ p ∈ S_good, (δ p : ℝ))
            ≤ ∑ p ∈ S_good, (constC r : ℝ) / ((p : ℝ) * Real.sqrt p) :=
              Finset.sum_le_sum hδ_bound
        _ = (constC r : ℝ) * ∑ p ∈ S_good, (1 : ℝ) / ((p : ℝ) * Real.sqrt p) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (constC r : ℝ) * (2 / Real.sqrt (primeCutoff r)) :=
              mul_le_mul_of_nonneg_left htail (by positivity)
        _ ≤ 1 / 4 := by
              have hC_pos : (0 : ℝ) < (constC r : ℝ) := Nat.cast_pos.mpr (constC_pos r)
              have hsq_ge : 8 * (constC r : ℝ) ≤ Real.sqrt (primeCutoff r) := by
                have h1 : (8 * (constC r : ℝ)) ^ 2 ≤ (primeCutoff r : ℝ) := by
                  exact_mod_cast primeCutoff_ge_sq r
                have h2 := Real.sqrt_le_sqrt h1
                rwa [Real.sqrt_sq (by positivity)] at h2
              have hsq_pos : 0 < Real.sqrt (primeCutoff r) := by linarith
              rw [mul_div_assoc', div_le_div_iff₀ hsq_pos (by norm_num)]
              linarith
    linarith
  -- Combine all three bounds
  dsimp only
  change localDensityConst r ≤ (solCount r d a M : ℝ) / ((M : ℝ) ^ (r - 1))
  rw [hratio_prod, hpart1, hpart2]
  unfold localDensityConst
  have h1_nn : (0 : ℝ) ≤ (1 : ℝ) / ((smallModulus r : ℝ) ^ (r - 1)) := by positivity
  have h2_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ maxBadPrimes r := by positivity
  have h3_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) := by norm_num
  have hmul1 : (1 / 2 : ℝ) ^ maxBadPrimes r * (3 / 4 : ℝ) ≤
      (∏ p ∈ S_bad, ratio p) * (∏ p ∈ S_good, ratio p) :=
    mul_le_mul hbad_bound hgood_bound h3_nn (h2_nn.trans hbad_bound)
  have hmul2 : ((1 : ℝ) / ((smallModulus r : ℝ) ^ (r - 1))) *
      ((1 / 2 : ℝ) ^ maxBadPrimes r * (3 / 4 : ℝ)) ≤
      (∏ p ∈ S_small, ratio p) * ((∏ p ∈ S_bad, ratio p) * (∏ p ∈ S_good, ratio p)) :=
    mul_le_mul hsmall_bound hmul1 (mul_nonneg h2_nn h3_nn) (h1_nn.trans hsmall_bound)
  have heq : (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ maxBadPrimes r / ((smallModulus r : ℝ) ^ (r - 1)) =
      (1 / ((smallModulus r : ℝ) ^ (r - 1))) * ((1 / 2 : ℝ) ^ maxBadPrimes r * (3 / 4 : ℝ)) := by
    ring
  rw [heq]
  exact hmul2

/-! ### Section 3: Box counting and uniform progression lower bounds for `orderedRFullCount` -/

/-- Uniform threshold constant `C_r = r * D * 2^r` for the box-counting regime `X ≥ C_r M^r`. -/
noncomputable def thresholdConst (r : ℕ) : ℕ :=
  r * maxCoeff r * 2 ^ r

/-- Uniform density constant `c_r > 0` for `orderedRFullCount r X a M ≥ c_r * X / M`. -/
noncomputable def densityConst (r : ℕ) : ℝ :=
  localDensityConst r / ((2 : ℝ) ^ r * (r : ℝ) * (maxCoeff r : ℝ))

theorem thresholdConst_pos {r : ℕ} (hr : 1 ≤ r) : 0 < thresholdConst r := by
  unfold thresholdConst
  have hD := maxCoeff_pos r
  positivity

theorem densityConst_pos {r : ℕ} (hr : 1 ≤ r) : 0 < densityConst r := by
  unfold densityConst
  have hL := localDensityConst_pos r
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD' : (0 : ℝ) < (maxCoeff r : ℝ) := Nat.cast_pos.mpr (maxCoeff_pos r)
  positivity

/-- Largest integer `L` with `L ^ r ≤ B`, constructed cleanly in `ℕ` without `Real.rpow`. -/
private theorem exists_max_nat_root {r : ℕ} (hr : 1 ≤ r) (B : ℕ) :
    ∃ L : ℕ, L ^ r ≤ B ∧ B < (L + 1) ^ r := by
  classical
  have hex : ∃ n : ℕ, B < n ^ r := by
    refine ⟨B + 1, ?_⟩
    calc
      B < B + 1 := Nat.lt_succ_self B
      _ = (B + 1) ^ 1 := (pow_one _).symm
      _ ≤ (B + 1) ^ r := Nat.pow_le_pow_right (Nat.succ_pos B) hr
  let n := Nat.find hex
  have hn_gt : B < n ^ r := Nat.find_spec hex
  have hn_pos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    rw [hn0, zero_pow (by omega)] at hn_gt
    omega
  refine ⟨n - 1, ?_, ?_⟩
  · have hnot : ¬ B < (n - 1) ^ r := Nat.find_min hex (by omega)
    omega
  · rwa [Nat.sub_add_cancel hn_pos]

/-- Main box-counting theorem: for any `M ≥ 1`, `X ≥ thresholdConst r * M ^ r`, and `a : ℕ`
satisfying `(4 ≤ r ∧ a.Coprime M) ∨ 5 ≤ r`,
`densityConst r * (X / M) ≤ orderedRFullCount r X a M`. -/
theorem orderedRFullCount_lower_general {r X a M : ℕ}
    (hM : 1 ≤ M) (hX : thresholdConst r * M ^ r ≤ X)
    (hcond : (4 ≤ r ∧ a.Coprime M) ∨ 5 ≤ r) :
    densityConst r * ((X : ℝ) / (M : ℝ)) ≤ (orderedRFullCount r X a M : ℝ) := by
  classical
  have hr4 : 4 ≤ r := by rcases hcond with ⟨h4, _⟩ | h5 <;> omega
  have hr1 : 1 ≤ r := by omega
  let A : Fin (smallModulus r) := ⟨a % smallModulus r, Nat.mod_lt _ (smallModulus_pos r)⟩
  let d : Fin r → ℕ := coeffVec r A
  set D := maxCoeff r
  have hD_pos : 0 < D := maxCoeff_pos r
  have hrD_pos : 0 < r * D := Nat.mul_pos (by omega) hD_pos
  set B := X / (r * D)
  obtain ⟨L, hL_le, hL_gt⟩ := exists_max_nat_root hr1 B
  -- Show 2 * M ≤ L
  have h2M_pow : (2 * M) ^ r ≤ B := by
    rw [Nat.le_div_iff_mul_le hrD_pos]
    calc
      (2 * M) ^ r * (r * D) = r * D * 2 ^ r * M ^ r := by rw [mul_pow]; ring
      _ = thresholdConst r * M ^ r := rfl
      _ ≤ X := hX
  have h2M_le_L : 2 * M ≤ L := by
    by_contra h
    have hlt : L + 1 ≤ 2 * M := by omega
    have hpow : (L + 1) ^ r ≤ (2 * M) ^ r := Nat.pow_le_pow_left hlt r
    omega
  set q := L / M
  have hq_ge2 : 2 ≤ q := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  -- Map each (u : sol mod M, t : Fin r → Fin q) injectively into orderedRFullFinset r X a M
  let sols := Finset.univ.filter fun u : Fin r → Fin M =>
    (∑ j, d j * (u j).val ^ r) ≡ a [MOD M]
  let coord (u : Fin r → Fin M) (t : Fin r → Fin q) (j : Fin r) : ℕ :=
    if (u j).val = 0 then ((t j).val + 1) * M else (t j).val * M + (u j).val
  have hcoord_pos : ∀ u t j, 0 < coord u t j := by
    intro u t j
    unfold coord
    split_ifs with h0
    · exact Nat.mul_pos (Nat.succ_pos _) (by omega)
    · omega
  have hcoord_le : ∀ u t j, coord u t j ≤ L := by
    intro u t j
    unfold coord
    have ht1 : (t j).val + 1 ≤ q := (t j).isLt
    have hqM : q * M ≤ L := Nat.div_mul_le_self L M
    have hmul : ((t j).val + 1) * M ≤ q * M := Nat.mul_le_mul_right M ht1
    split_ifs with h0
    · exact hmul.trans hqM
    · have hu : (u j).val < M := (u j).isLt
      rw [add_mul, one_mul] at hmul
      omega
  have hcoord_mod : ∀ u t j, coord u t j ≡ (u j).val [MOD M] := by
    intro u t j
    unfold coord
    split_ifs with h0
    · rw [h0]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M _)
    · simp [Nat.ModEq, Nat.mul_add_mod_self_right]
  let embed (p : sols × (Fin r → Fin q)) : Fin r → ℕ :=
    fun j => d j * (coord p.1.val p.2 j) ^ r
  have hembed_mem : ∀ p : sols × (Fin r → Fin q), embed p ∈ orderedRFullFinset r X a M := by
    intro ⟨⟨u, hu⟩, t⟩
    rw [mem_orderedRFullFinset]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      exact isRFull_mul_pow (coeffVec_isRFull r A j) (hcoord_pos u t j)
    · calc
        (∑ j : Fin r, d j * (coord u t j) ^ r)
            ≤ ∑ _j : Fin r, D * L ^ r := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact Nat.mul_le_mul (coeffVec_le_maxCoeff r A j)
                (Nat.pow_le_pow_left (hcoord_le u t j) r)
        _ = r * D * L ^ r := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
        _ ≤ r * D * B := Nat.mul_le_mul_left (r * D) hL_le
        _ ≤ X := Nat.mul_div_le X (r * D)
    · have hsum_mod : (∑ j : Fin r, d j * (coord u t j) ^ r) ≡
          ∑ j : Fin r, d j * (u j).val ^ r [MOD M] :=
        finset_sum_modEq Finset.univ fun j _ => ((hcoord_mod u t j).pow r).mul_left (d j)
      exact hsum_mod.trans (mem_filter.mp hu).2
  have hembed_inj : Function.Injective embed := by
    intro ⟨⟨u₁, hu₁⟩, t₁⟩ ⟨⟨u₂, hu₂⟩, t₂⟩ heq
    have hcoord_eq : ∀ j, coord u₁ t₁ j = coord u₂ t₂ j := by
      intro j
      have hj : d j * (coord u₁ t₁ j) ^ r = d j * (coord u₂ t₂ j) ^ r := congrFun heq j
      have hpow : (coord u₁ t₁ j) ^ r = (coord u₂ t₂ j) ^ r :=
        Nat.eq_of_mul_eq_mul_left (coeffVec_pos r A j) hj
      exact Nat.pow_left_injective (by omega : r ≠ 0) hpow
    have hu_eq : u₁ = u₂ := by
      funext j
      have hm1 := hcoord_mod u₁ t₁ j
      have hm2 := hcoord_mod u₂ t₂ j
      rw [hcoord_eq j] at hm1
      have hmod : (u₁ j).val ≡ (u₂ j).val [MOD M] := hm1.symm.trans hm2
      apply Fin.ext
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (u₁ j).isLt, Nat.mod_eq_of_lt (u₂ j).isLt] using hmod
    subst hu_eq
    have ht_eq : t₁ = t₂ := by
      funext j
      have hc := hcoord_eq j
      unfold coord at hc
      split_ifs at hc with h0
      · have hmul : ((t₁ j).val + 1) * M = ((t₂ j).val + 1) * M := hc
        have h1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) hmul
        exact Fin.ext (by omega)
      · have hmul : (t₁ j).val * M = (t₂ j).val * M := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) hmul)
    subst ht_eq
    rfl
  -- Cardinality lower bound in ℕ: solCount * q^r ≤ orderedRFullCount
  have hcard_nat : solCount r d a M * q ^ r ≤ orderedRFullCount r X a M := by
    unfold orderedRFullCount
    have hcard_dom : Fintype.card (sols × (Fin r → Fin q)) = solCount r d a M * q ^ r := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
      rfl
    rw [← hcard_dom]
    calc
      Fintype.card (sols × (Fin r → Fin q)) = (Finset.univ.image embed).card := by
        rw [Finset.card_image_of_injective _ hembed_inj, Finset.card_univ]
      _ ≤ (orderedRFullFinset r X a M).card := Finset.card_le_card fun y hy => by
        obtain ⟨p, _, rfl⟩ := mem_image.mp hy
        exact hembed_mem p
  -- Analytic comparison: (q : ℝ)^r ≥ X / (2^r * r * D * M^r)
  have hq_real : (X : ℝ) / ((2 : ℝ) ^ r * (r : ℝ) * (D : ℝ) * (M : ℝ) ^ r) ≤ (q : ℝ) ^ r := by
    have hL1_le_2qM : L + 1 ≤ 2 * q * M := by
      have hdiv : L < (q + 1) * M := by
        rw [mul_comm]; exact Nat.lt_mul_div_succ L (by omega)
      have h2q : q + 1 ≤ 2 * q := by omega
      have hmul : (q + 1) * M ≤ 2 * q * M := Nat.mul_le_mul_right M h2q
      omega
    have hX_lt : X < (B + 1) * (r * D) := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ X hrD_pos
    have hX_le : X ≤ (L + 1) ^ r * (r * D) := by
      have h1 : B + 1 ≤ (L + 1) ^ r := hL_gt
      exact (Nat.le_of_lt hX_lt).trans (Nat.mul_le_mul_right (r * D) h1)
    have hX_le2 : X ≤ (2 * q * M) ^ r * (r * D) :=
      hX_le.trans (Nat.mul_le_mul_right (r * D) (Nat.pow_le_pow_left hL1_le_2qM r))
    have hX_real : (X : ℝ) ≤ ((2 : ℝ) ^ r * (r : ℝ) * (D : ℝ) * (M : ℝ) ^ r) * (q : ℝ) ^ r := by
      have hcast : (X : ℝ) ≤ ((2 * q * M) ^ r * (r * D) : ℕ) := by exact_mod_cast hX_le2
      push_cast at hcast
      rw [mul_pow, mul_pow] at hcast
      linarith
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ r * (r : ℝ) * (D : ℝ) * (M : ℝ) ^ r := by
      have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
      have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    exact (div_le_iff₀' hden_pos).2 hX_real
  -- Combine uniform_solCount_lower with hq_real
  have hsol_lower := uniform_solCount_lower hM hcond
  change localDensityConst r ≤ (solCount r d a M : ℝ) / ((M : ℝ) ^ (r - 1)) at hsol_lower
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsol_mul : localDensityConst r * (M : ℝ) ^ (r - 1) ≤ (solCount r d a M : ℝ) :=
    (le_div_iff₀ (pow_pos hM_pos (r - 1))).1 hsol_lower
  have hcard_real : (solCount r d a M : ℝ) * (q : ℝ) ^ r ≤ (orderedRFullCount r X a M : ℝ) := by
    exact_mod_cast hcard_nat
  have hM_pow : (M : ℝ) ^ r = (M : ℝ) ^ (r - 1) * (M : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hr1]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  calc
    densityConst r * ((X : ℝ) / (M : ℝ))
        = (localDensityConst r * (M : ℝ) ^ (r - 1)) *
            ((X : ℝ) / ((2 : ℝ) ^ r * (r : ℝ) * (D : ℝ) * (M : ℝ) ^ r)) := by
          change (localDensityConst r / ((2 : ℝ) ^ r * (r : ℝ) * (D : ℝ))) * ((X : ℝ) / (M : ℝ)) = _
          rw [hM_pow]
          field_simp [hM_pos.ne', hr_pos.ne', hD_posR.ne']
    _ ≤ (solCount r d a M : ℝ) * (q : ℝ) ^ r :=
          mul_le_mul hsol_mul hq_real (by positivity) (by positivity)
    _ ≤ (orderedRFullCount r X a M : ℝ) := hcard_real

/-- Headline theorem for `r ≥ 4` and coprime residue classes `gcd(a, M) = 1`:
there exist uniform constants `c_r > 0` and `C_r > 0` (independent of `a, M, X`)
such that `T_r(X; a, M) ≥ c_r X / M` whenever `M ≥ 1`, `X ≥ C_r M^r`, and `gcd(a, M) = 1`. -/
theorem erdos940_ordered_progression_coprime {r : ℕ} (hr : 4 ≤ r) :
    ∃ (c : ℝ) (C : ℕ), 0 < c ∧ 0 < C ∧
      ∀ (X a M : ℕ), 1 ≤ M → a.Coprime M → C * M ^ r ≤ X →
        c * ((X : ℝ) / (M : ℝ)) ≤ (orderedRFullCount r X a M : ℝ) :=
  ⟨densityConst r, thresholdConst r, densityConst_pos (by omega), thresholdConst_pos (by omega),
    fun _ _ _ hM hcop hX => orderedRFullCount_lower_general hM hX (Or.inl ⟨hr, hcop⟩)⟩

/-- Headline theorem for `r ≥ 5` with NO coprimality restriction on `a`:
there exist uniform constants `c_r > 0` and `C_r > 0` (independent of `a, M, X`)
such that `T_r(X; a, M) ≥ c_r X / M` whenever `M ≥ 1` and `X ≥ C_r M^r`. -/
theorem erdos940_ordered_progression {r : ℕ} (hr : 5 ≤ r) :
    ∃ (c : ℝ) (C : ℕ), 0 < c ∧ 0 < C ∧
      ∀ (X a M : ℕ), 1 ≤ M → C * M ^ r ≤ X →
        c * ((X : ℝ) / (M : ℝ)) ≤ (orderedRFullCount r X a M : ℝ) :=
  ⟨densityConst r, thresholdConst r, densityConst_pos (by omega), thresholdConst_pos (by omega),
    fun _ _ _ hM hX => orderedRFullCount_lower_general hM hX (Or.inr hr)⟩

end Erdos940
