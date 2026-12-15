import MathProofs.Erdos940.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset

namespace Erdos940

/-- Constant `C = (r - 1)^r + 1` controlling large-prime exponential-sum losses. -/
def constC (r : ℕ) : ℕ :=
  (r - 1) ^ r + 1

/-- Prime cutoff `P₀ = (8 C)² + 2 r` separating small primes from large primes. -/
def primeCutoff (r : ℕ) : ℕ :=
  (8 * constC r) ^ 2 + 2 * r

/-- Finite set of small primes `p ≤ P₀`. -/
def smallPrimes (r : ℕ) : Finset ℕ :=
  (Finset.range (primeCutoff r + 1)).filter Nat.Prime

/-- Small-prime Hensel lifting exponent `J_p = 2 v_p(r) + 1`. -/
def liftExp (r p : ℕ) : ℕ :=
  2 * r.factorization p + 1

/-- Modulus `Q = ∏_{p ≤ P₀} p^{J_p}` encoding all small-prime congruence conditions. -/
def smallModulus (r : ℕ) : ℕ :=
  ∏ p ∈ smallPrimes r, p ^ liftExp r p

/-- Universal exponent `L = r · φ(Q) + 1` preserving unit/zero classes mod `p^{J_p}`
and making every `t^L` an `r`-full integer. -/
def powerExp (r : ℕ) : ℕ :=
  r * Nat.totient (smallModulus r) + 1

theorem constC_pos (r : ℕ) : 0 < constC r := by
  unfold constC; omega

theorem primeCutoff_ge_sq (r : ℕ) : (8 * constC r) ^ 2 ≤ primeCutoff r := by
  unfold primeCutoff; omega

theorem lt_primeCutoff (r : ℕ) : r < primeCutoff r := by
  have hc : 1 ≤ constC r := constC_pos r
  unfold primeCutoff
  nlinarith

theorem mem_smallPrimes {r p : ℕ} :
    p ∈ smallPrimes r ↔ p.Prime ∧ p ≤ primeCutoff r := by
  simp only [smallPrimes, mem_filter, mem_range, Nat.lt_succ_iff, and_comm]

theorem smallModulus_pos (r : ℕ) : 0 < smallModulus r := by
  unfold smallModulus
  exact Finset.prod_pos fun p hp => Nat.pow_pos ((mem_smallPrimes.mp hp).1.pos)

theorem pow_liftExp_dvd_smallModulus {r p : ℕ} (hp : p ∈ smallPrimes r) :
    p ^ liftExp r p ∣ smallModulus r :=
  Finset.dvd_prod_of_mem _ hp

theorem powerExp_ge (r : ℕ) : r ≤ powerExp r := by
  unfold powerExp
  have hphi : 1 ≤ Nat.totient (smallModulus r) :=
    Nat.totient_pos.mpr (smallModulus_pos r)
  nlinarith

theorem smallModulus_coprime_of_gt {r q : ℕ} (hq : q.Prime) (hgt : primeCutoff r < q) :
    Nat.Coprime (smallModulus r) q := by
  unfold smallModulus
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hp' := mem_smallPrimes.mp hp
  have hne : p ≠ q := by omega
  exact ((Nat.coprime_primes hp'.1 hq).2 hne).pow_left _

/-- Prescribed residue for coordinate `j` modulo `p^{J_p}` given target `A`. -/
def smallPresc (r A : ℕ) (j : Fin r) (p : ℕ) : ℕ :=
  if p ∣ A then
    if j.val = 0 then A + p ^ liftExp r p - 1
    else if j.val = 1 then 1
    else 0
  else
    if j.val = 0 then A else 0

theorem smallPresc_zero_coprime {r A p : ℕ} (hr : 2 ≤ r) (hp : p.Prime) :
    p.Coprime (smallPresc r A ⟨0, by omega⟩ p) := by
  unfold smallPresc
  by_cases hpa : p ∣ A
  · simp only [hpa, ite_true]
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have hpow : p ∣ p ^ liftExp r p := dvd_pow_self p (by unfold liftExp; omega)
    have hsum : p ∣ A + p ^ liftExp r p := dvd_add hpa hpow
    have hpos : 1 ≤ A + p ^ liftExp r p := by
      have : 1 ≤ p ^ liftExp r p := Nat.one_le_pow _ _ hp.pos
      omega
    have h1 : p ∣ 1 := by
      have hsub : A + p ^ liftExp r p - (A + p ^ liftExp r p - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hsum hdvd
    exact hp.not_dvd_one h1
  · simp only [hpa, ite_false, ite_true]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hpa

theorem smallPresc_unit_or_zero {r A p : ℕ} (hp : p.Prime) (j : Fin r) :
    p.Coprime (smallPresc r A j p) ∨ smallPresc r A j p = 0 := by
  unfold smallPresc
  by_cases hpa : p ∣ A
  · simp only [hpa, ite_true]
    by_cases h0 : j.val = 0
    · left
      simp only [h0, ite_true]
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      have hpow : p ∣ p ^ liftExp r p := dvd_pow_self p (by unfold liftExp; omega)
      have hsum : p ∣ A + p ^ liftExp r p := dvd_add hpa hpow
      have hpos : 1 ≤ A + p ^ liftExp r p := by
        have : 1 ≤ p ^ liftExp r p := Nat.one_le_pow _ _ hp.pos
        omega
      have h1 : p ∣ 1 := by
        have hsub : A + p ^ liftExp r p - (A + p ^ liftExp r p - 1) = 1 := by omega
        rw [← hsub]
        exact Nat.dvd_sub hsum hdvd
      exact hp.not_dvd_one h1
    · by_cases h1 : j.val = 1
      · left; simp [h1]
      · right; simp [h0, h1]
  · simp only [hpa, ite_false]
    by_cases h0 : j.val = 0
    · left; simp only [h0, ite_true]; exact (Nat.Prime.coprime_iff_not_dvd hp).2 hpa
    · right; simp [h0]

theorem sum_smallPresc_modEq {r A p : ℕ} (hr : 2 ≤ r) (hp : p.Prime) :
    (∑ j : Fin r, smallPresc r A j p) ≡ A [MOD p ^ liftExp r p] := by
  let j0 : Fin r := ⟨0, by omega⟩
  let j1 : Fin r := ⟨1, by omega⟩
  have h01 : j0 ≠ j1 := by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  by_cases hpa : p ∣ A
  · have hsum : (∑ j : Fin r, smallPresc r A j p) =
        smallPresc r A j0 p + smallPresc r A j1 p := by
      rw [← Finset.add_sum_erase _ _ (mem_univ j0)]
      have hj1 : j1 ∈ Finset.univ.erase j0 := mem_erase.mpr ⟨h01.symm, mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hj1]
      have hrest : (∑ j ∈ (Finset.univ.erase j0).erase j1, smallPresc r A j p) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne1 : j ≠ j1 := (mem_erase.mp hj).1
        have hne0 : j ≠ j0 := (mem_erase.mp (mem_erase.mp hj).2).1
        have hv0 : j.val ≠ 0 := fun h => hne0 (Fin.ext h)
        have hv1 : j.val ≠ 1 := fun h => hne1 (Fin.ext h)
        simp [smallPresc, hpa, hv0, hv1]
      rw [hrest, add_zero]
    rw [hsum]
    have hpow : 1 ≤ p ^ liftExp r p := Nat.one_le_pow _ _ hp.pos
    have hval : smallPresc r A j0 p + smallPresc r A j1 p = A + p ^ liftExp r p := by
      simp only [smallPresc, hpa, ite_true, j0, j1, Nat.one_ne_zero, ite_false]
      omega
    rw [hval]
    exact Nat.ModEq.add_right_cancel' (p ^ liftExp r p) (by simp [Nat.ModEq])
  · have hsum : (∑ j : Fin r, smallPresc r A j p) = smallPresc r A j0 p := by
      rw [← Finset.add_sum_erase _ _ (mem_univ j0)]
      have hrest : (∑ j ∈ Finset.univ.erase j0, smallPresc r A j p) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne0 : j ≠ j0 := (mem_erase.mp hj).1
        have hv0 : j.val ≠ 0 := fun h => hne0 (Fin.ext h)
        simp [smallPresc, hpa, hv0]
      rw [hrest, add_zero]
    rw [hsum]
    simp only [smallPresc, hpa, ite_false, j0, ite_true]
    rfl

/-- Multi-modulus CRT over a finite set of pairwise coprime moduli. -/
theorem exists_crt_finset {ι : Type*} (S : Finset ι) (m a : ι → ℕ)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ x : ℕ, ∀ i ∈ S, x ≡ a i [MOD m i] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x0, hx0⟩ := ih fun u hu v hv hne =>
      hcop u (mem_insert_of_mem hu) v (mem_insert_of_mem hv) hne
    have hcop_prod : Nat.Coprime (m i) (∏ j ∈ S, m j) :=
      Nat.Coprime.prod_right fun j hj =>
        hcop i (mem_insert_self _ _) j (mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    let res := Nat.chineseRemainder hcop_prod (a i) x0
    refine ⟨res.val, fun u hu => ?_⟩
    rcases mem_insert.mp hu with rfl | huS
    · exact res.property.1
    · exact (res.property.2.of_dvd (Finset.dvd_prod_of_mem m huS)).trans (hx0 u huS)

/-- Raising to `L = powerExp r` preserves unit or zero residue classes mod `p^{J_p}`. -/
theorem pow_powerExp_modEq_of_unit_or_zero {r p x : ℕ} (hp : p ∈ smallPrimes r)
    (huz : p.Coprime x ∨ x ≡ 0 [MOD p ^ liftExp r p]) :
    x ^ powerExp r ≡ x [MOD p ^ liftExp r p] := by
  have hp_prime : p.Prime := (mem_smallPrimes.mp hp).1
  rcases huz with hunit | hzero
  · have hcop_pow : Nat.Coprime x (p ^ liftExp r p) := hunit.symm.pow_right _
    have hdvd_tot : Nat.totient (p ^ liftExp r p) ∣ r * Nat.totient (smallModulus r) :=
      dvd_mul_of_dvd_right (Nat.totient_dvd_of_dvd (pow_liftExp_dvd_smallModulus hp)) r
    rcases hdvd_tot with ⟨m, hm⟩
    have heuler : x ^ Nat.totient (p ^ liftExp r p) ≡ 1 [MOD p ^ liftExp r p] :=
      Nat.ModEq.pow_totient hcop_pow
    have hpow1 : x ^ (r * Nat.totient (smallModulus r)) ≡ 1 [MOD p ^ liftExp r p] := by
      rw [hm, pow_mul]
      simpa using heuler.pow m
    unfold powerExp
    rw [pow_succ]
    simpa using hpow1.mul_right x
  · have hpos : 1 ≤ powerExp r := by unfold powerExp; omega
    have hdvd : p ^ liftExp r p ∣ x := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hzero)
    have hdvd_pow : p ^ liftExp r p ∣ x ^ powerExp r :=
      dvd_pow hdvd (by omega)
    have hpow0 : x ^ powerExp r ≡ 0 [MOD p ^ liftExp r p] :=
      Nat.modEq_zero_iff_dvd.mpr hdvd_pow
    exact hpow0.trans hzero.symm

theorem finset_sum_modEq {ι : Type*} (S : Finset ι) {f g : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ S, f i ≡ g i [MOD m]) :
    (∑ i ∈ S, f i) ≡ (∑ i ∈ S, g i) [MOD m] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Existence of positive bases `t : Fin r → ℕ` matching `smallPresc r A` at all
small primes and having pairwise disjoint prime divisors above `primeCutoff r`. -/
theorem exists_disjoint_bases (r A : ℕ) :
    ∃ t : Fin r → ℕ,
      (∀ j, 0 < t j) ∧
      (∀ j, ∀ p ∈ smallPrimes r, t j ≡ smallPresc r A j p [MOD p ^ liftExp r p]) ∧
      (∀ p, p.Prime → primeCutoff r < p →
        ∀ i j : Fin r, p ∣ t i → p ∣ t j → i = j) := by
  classical
  have hstep : ∀ (k : ℕ) (hk : k ≤ r),
      ∃ t : Fin k → ℕ,
        (∀ j, 0 < t j) ∧
        (∀ j, ∀ p ∈ smallPrimes r,
          t j ≡ smallPresc r A ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ p [MOD p ^ liftExp r p]) ∧
        (∀ p, p.Prime → primeCutoff r < p →
          ∀ i j : Fin k, p ∣ t i → p ∣ t j → i = j) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun _ _ _ i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨tprev, hpos, hcong, hdisj⟩ := ih (by omega)
      -- CRT mod smallModulus r for coordinate k
      have hcop_small : ∀ p ∈ smallPrimes r, ∀ q ∈ smallPrimes r, p ≠ q →
          Nat.Coprime (p ^ liftExp r p) (q ^ liftExp r q) := by
        intro p hp q hq hne
        exact ((Nat.coprime_primes (mem_smallPrimes.mp hp).1 (mem_smallPrimes.mp hq).1).2 hne).pow _ _
      obtain ⟨u, hu⟩ := exists_crt_finset (smallPrimes r)
        (fun p => p ^ liftExp r p)
        (fun p => smallPresc r A ⟨k, hk⟩ p) hcop_small
      -- Product of all large prime factors of earlier bases
      let largeP : Finset ℕ :=
        (Finset.univ.biUnion fun i : Fin k => (tprev i).primeFactors).filter
          (fun q => primeCutoff r < q)
      let B : ℕ := ∏ q ∈ largeP, q
      have hB_pos : 0 < B := Finset.prod_pos fun q hq => by
        have hq' := (mem_filter.mp hq).1
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hq'
        exact (Nat.prime_of_mem_primeFactors hi).pos
      have hcop_QB : Nat.Coprime (smallModulus r) B := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq1 := (mem_filter.mp hq).1
        have hq2 := (mem_filter.mp hq).2
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hq1
        exact smallModulus_coprime_of_gt (Nat.prime_of_mem_primeFactors hi) hq2
      let res := Nat.chineseRemainder hcop_QB u 1
      let tk : ℕ := res.val + smallModulus r * B
      have htk_pos : 0 < tk := by
        have h1 : 0 < smallModulus r * B := Nat.mul_pos (smallModulus_pos r) hB_pos
        omega
      have htk_Q : tk ≡ u [MOD smallModulus r] := by
        have hadd : res.val + smallModulus r * B ≡ res.val [MOD smallModulus r] := by
          simp [Nat.ModEq, Nat.add_mul_mod_self_left]
        exact hadd.trans res.property.1
      have htk_B : tk ≡ 1 [MOD B] := by
        have hadd : res.val + smallModulus r * B ≡ res.val [MOD B] := by
          simp [Nat.ModEq, Nat.add_mul_mod_self_right]
        exact hadd.trans res.property.2
      let tnext : Fin (k + 1) → ℕ := Fin.snoc tprev tk
      refine ⟨tnext, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [tnext] using htk_pos
        · intro i; simpa [tnext] using hpos i
      · intro j p hp
        refine Fin.lastCases ?_ ?_ j
        · simp only [tnext, Fin.snoc_last, Fin.val_last]
          exact (htk_Q.of_dvd (pow_liftExp_dvd_smallModulus hp)).trans (hu p hp)
        · intro i
          simpa [tnext] using hcong i p hp
      · intro p hp hgt i j
        refine Fin.lastCases ?_ ?_ i
        · refine Fin.lastCases ?_ ?_ j
          · intro _ _; rfl
          · intro j' hpi hpj
            exfalso
            have hpi' : p ∣ tk := by simpa [tnext] using hpi
            have hpj' : p ∣ tprev j' := by simpa [tnext] using hpj
            have hmem : p ∈ largeP := by
              refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨j', mem_univ _, ?_⟩, hgt⟩
              exact Nat.mem_primeFactors.mpr ⟨hp, hpj', (hpos j').ne'⟩
            have hpB : p ∣ B := Finset.dvd_prod_of_mem id hmem
            have h1 : tk ≡ 1 [MOD p] := htk_B.of_dvd hpB
            have h0 : tk ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpi'
            have h01 : 0 ≡ 1 [MOD p] := h0.symm.trans h1
            have hd1 : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp h01.symm
            exact hp.not_dvd_one hd1
        · intro i'
          refine Fin.lastCases ?_ ?_ j
          · intro hpi hpj
            exfalso
            have hpi' : p ∣ tprev i' := by simpa [tnext] using hpi
            have hpj' : p ∣ tk := by simpa [tnext] using hpj
            have hmem : p ∈ largeP := by
              refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨i', mem_univ _, ?_⟩, hgt⟩
              exact Nat.mem_primeFactors.mpr ⟨hp, hpi', (hpos i').ne'⟩
            have hpB : p ∣ B := Finset.dvd_prod_of_mem id hmem
            have h1 : tk ≡ 1 [MOD p] := htk_B.of_dvd hpB
            have h0 : tk ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpj'
            have h01 : 0 ≡ 1 [MOD p] := h0.symm.trans h1
            have hd1 : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp h01.symm
            exact hp.not_dvd_one hd1
          · intro j' hpi hpj
            have hpi' : p ∣ tprev i' := by simpa [tnext] using hpi
            have hpj' : p ∣ tprev j' := by simpa [tnext] using hpj
            exact congrArg Fin.castSucc (hdisj p hp hgt i' j' hpi' hpj')
  simpa using hstep r le_rfl

/-- Canonical coefficient vector `d(A)` indexed by `A : Fin (smallModulus r)`. -/
noncomputable def coeffVec (r : ℕ) (A : Fin (smallModulus r)) : Fin r → ℕ :=
  fun j => (Classical.choose (exists_disjoint_bases r A.val) j) ^ powerExp r

theorem coeffVec_pos (r : ℕ) (A : Fin (smallModulus r)) (j : Fin r) :
    0 < coeffVec r A j :=
  Nat.pow_pos ((Classical.choose_spec (exists_disjoint_bases r A.val)).1 j)

theorem coeffVec_isRFull (r : ℕ) (A : Fin (smallModulus r)) (j : Fin r) :
    IsRFull r (coeffVec r A j) :=
  isRFull_pow ((Classical.choose_spec (exists_disjoint_bases r A.val)).1 j) (powerExp_ge r)

theorem coeffVec_modEq_presc (r : ℕ) (A : Fin (smallModulus r)) (j : Fin r)
    {p : ℕ} (hp : p ∈ smallPrimes r) :
    coeffVec r A j ≡ smallPresc r A.val j p [MOD p ^ liftExp r p] := by
  have hspec := Classical.choose_spec (exists_disjoint_bases r A.val)
  set t := Classical.choose (exists_disjoint_bases r A.val)
  have ht : t j ≡ smallPresc r A.val j p [MOD p ^ liftExp r p] := hspec.2.1 j p hp
  have hp' : p.Prime := (mem_smallPrimes.mp hp).1
  have huz : p.Coprime (t j) ∨ t j ≡ 0 [MOD p ^ liftExp r p] := by
    rcases smallPresc_unit_or_zero hp' j (r := r) (A := A.val) with hunit | hzero
    · left
      have htp : t j ≡ smallPresc r A.val j p [MOD p] :=
        ht.of_dvd (dvd_pow_self p (by unfold liftExp; omega))
      rw [Nat.Prime.coprime_iff_not_dvd hp']
      intro hdvd
      have hdvd' : p ∣ smallPresc r A.val j p :=
        Nat.modEq_zero_iff_dvd.mp (htp.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
      exact (Nat.Prime.coprime_iff_not_dvd hp').1 hunit hdvd'
    · right
      rwa [hzero] at ht
  exact (pow_powerExp_modEq_of_unit_or_zero hp huz).trans ht

theorem coeffVec_zero_coprime {r : ℕ} (hr : 2 ≤ r) (A : Fin (smallModulus r))
    {p : ℕ} (hp : p ∈ smallPrimes r) :
    p.Coprime (coeffVec r A ⟨0, by omega⟩) := by
  have hp' := (mem_smallPrimes.mp hp).1
  have hcong := (coeffVec_modEq_presc r A ⟨0, by omega⟩ hp).of_dvd
    (dvd_pow_self p (by unfold liftExp; omega))
  rw [Nat.Prime.coprime_iff_not_dvd hp']
  intro hdvd
  have hdvd' : p ∣ smallPresc r A.val ⟨0, by omega⟩ p :=
    Nat.modEq_zero_iff_dvd.mp (hcong.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
  exact (Nat.Prime.coprime_iff_not_dvd hp').1 (smallPresc_zero_coprime hr hp') hdvd'

theorem sum_coeffVec_modEq {r : ℕ} (hr : 2 ≤ r) (A : Fin (smallModulus r))
    {p : ℕ} (hp : p ∈ smallPrimes r) :
    (∑ j : Fin r, coeffVec r A j) ≡ A.val [MOD p ^ liftExp r p] := by
  have h1 : (∑ j : Fin r, coeffVec r A j) ≡ ∑ j : Fin r, smallPresc r A.val j p
      [MOD p ^ liftExp r p] :=
    finset_sum_modEq Finset.univ fun j _ => coeffVec_modEq_presc r A j hp
  exact h1.trans (sum_smallPresc_modEq hr (mem_smallPrimes.mp hp).1)

theorem coeffVec_large_prime_disjoint (r : ℕ) (A : Fin (smallModulus r))
    {p : ℕ} (hp : p.Prime) (hgt : primeCutoff r < p)
    {i j : Fin r} (hi : p ∣ coeffVec r A i) (hj : p ∣ coeffVec r A j) :
    i = j := by
  have hspec := Classical.choose_spec (exists_disjoint_bases r A.val)
  exact hspec.2.2 p hp hgt i j (hp.dvd_of_dvd_pow hi) (hp.dvd_of_dvd_pow hj)

/-- Uniform upper bound `D ≥ 1` on all coefficients in the finite family for fixed `r`. -/
noncomputable def maxCoeff (r : ℕ) : ℕ :=
  1 + Finset.univ.sup fun A : Fin (smallModulus r) =>
    Finset.univ.sup fun j : Fin r => coeffVec r A j

theorem maxCoeff_pos (r : ℕ) : 0 < maxCoeff r := by
  unfold maxCoeff; omega

theorem coeffVec_le_maxCoeff (r : ℕ) (A : Fin (smallModulus r)) (j : Fin r) :
    coeffVec r A j ≤ maxCoeff r := by
  have h1 : coeffVec r A j ≤ Finset.univ.sup (fun j' : Fin r => coeffVec r A j') :=
    Finset.le_sup (f := fun j' : Fin r => coeffVec r A j') (mem_univ j)
  have h2 : Finset.univ.sup (fun j' : Fin r => coeffVec r A j') ≤
      Finset.univ.sup (fun A' : Fin (smallModulus r) =>
        Finset.univ.sup fun j' : Fin r => coeffVec r A' j') :=
    Finset.le_sup (f := fun A' : Fin (smallModulus r) =>
      Finset.univ.sup fun j' : Fin r => coeffVec r A' j') (mem_univ A)
  unfold maxCoeff
  omega

/-- Finite set of large primes dividing some coordinate of `coeffVec r A`. -/
noncomputable def badLargePrimes (r : ℕ) (A : Fin (smallModulus r)) : Finset ℕ :=
  (Finset.univ.biUnion fun j : Fin r => (coeffVec r A j).primeFactors).filter
    (fun p => primeCutoff r < p)

theorem mem_badLargePrimes {r : ℕ} {A : Fin (smallModulus r)} {p : ℕ} :
    p ∈ badLargePrimes r A ↔ p.Prime ∧ primeCutoff r < p ∧ ∃ j : Fin r, p ∣ coeffVec r A j := by
  simp only [badLargePrimes, mem_filter, mem_biUnion, mem_univ, true_and, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨j, hp, hdvd, _⟩, hgt⟩
    exact ⟨hp, hgt, j, hdvd⟩
  · rintro ⟨hp, hgt, j, hdvd⟩
    exact ⟨⟨j, hp, hdvd, (coeffVec_pos r A j).ne'⟩, hgt⟩

/-- Uniform upper bound on the number of large bad primes over the entire finite family. -/
noncomputable def maxBadPrimes (r : ℕ) : ℕ :=
  Finset.univ.sup fun A : Fin (smallModulus r) => (badLargePrimes r A).card

theorem badLargePrimes_card_le (r : ℕ) (A : Fin (smallModulus r)) :
    (badLargePrimes r A).card ≤ maxBadPrimes r :=
  Finset.le_sup (f := fun A' : Fin (smallModulus r) => (badLargePrimes r A').card) (mem_univ A)

end Erdos940
