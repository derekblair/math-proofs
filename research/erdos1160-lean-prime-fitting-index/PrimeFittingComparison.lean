import CoprimeFitting

namespace PrimeFittingComparison
open scoped BigOperators
open PrimePowerComparison

theorem omega_eq (k : ℕ) :
    NilpotentOddComparison.omegaCount k = k.primeFactorsList.length := by
  unfold NilpotentOddComparison.omegaCount
  calc
    _ = ∑ p ∈ k.primeFactors, k.factorization p :=
      Finset.sum_finset_coe (fun p => k.factorization p) k.primeFactors
    _ = _ := by
      simp_rw [← Nat.primeFactorsList_count_eq]
      exact List.sum_toFinset_count_eq_length _

theorem charge_prime_le (k q : ℕ) (hq : q.Prime) :
    CoprimeFitting.relatorCharge k q ≤ 1 := by
  unfold CoprimeFitting.relatorCharge
  rw [Nat.primeFactorsList_prime hq]
  simp only [List.length_singleton]
  split <;> decide

theorem primeQ_bound {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsSolvable (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i=j)
    {k q : ℕ} (hk0 : k ≠ 0) (hqp : q.Prime)
    (hk : ∀ i, Nat.card (SolubleFitting.fitting (G := G i)) = k)
    (hq : ∀ i, Nat.card (G i ⧸ SolubleFitting.fitting (G := G i)) = q) :
    Finite I ∧ Nat.card I ≤ (∏ p : NilpotentOddComparison.Primes k,
      (k.factorization p+1)*p.val^((k.factorization p)^3/8)) *
      k^(NilpotentOddComparison.omegaCount k+1) := by
  let Q (i : I) := G i ⧸ SolubleFitting.fitting (G := G i)
  let e := NilpotentOddComparison.typeSetoid Q
  let J := Quotient e
  let d : I → J := Quotient.mk e
  let _ : Fact q.Prime := ⟨hqp⟩
  have hJ : Subsingleton J := by
    constructor
    intro u v
    have hi (i : I) : IsCyclic (Q i) := isCyclic_of_prime_card (hq i)
    let el := zmodCyclicMulEquiv (hi u.out)
    let er := zmodCyclicMulEquiv (hi v.out)
    have hr : Nat.card (Q u.out) = Nat.card (Q v.out) := (hq _).trans (hq _).symm
    let eq : Multiplicative (ZMod (Nat.card (Q u.out))) ≃* Multiplicative (ZMod (Nat.card (Q v.out))) :=
      hr ▸ MulEquiv.refl _
    have hu : d u.out = d v.out := Quotient.sound ⟨el.symm.trans (eq.trans er)⟩
    simpa only [d,Quotient.out_eq'] using hu
  let _ := hJ
  obtain ⟨hF,hf,hb⟩ := CoprimeFitting.fitting_partition_sylow_bound G different k q hk0
    hqp.ne_zero hk hq
  change Nat.card I ≤ (∏ p : NilpotentOddComparison.Primes k,
      (k.factorization p+1)*p.val^((k.factorization p)^3/8)) * Nat.card J * _ at hb
  let _ : Finite J := hF
  have hc := (Finite.card_le_one_iff_subsingleton (α := J)).mpr hJ
  refine ⟨hf,hb.trans ?_⟩
  have hu : k.primeFactorsList.length * q.primeFactorsList.length +
      CoprimeFitting.relatorCharge k q ≤ NilpotentOddComparison.omegaCount k + 1 := by
    rw [Nat.primeFactorsList_prime hqp, List.length_singleton,mul_one,omega_eq]
    exact Nat.add_le_add_left (charge_prime_le k q hqp) _
  simpa only [mul_one] using Nat.mul_le_mul
    (Nat.mul_le_mul_left _ hc) (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hk0) hu)

private theorem power8_primeQ {k m : ℕ} (hk0 : k ≠ 0) (hk : ¬2 ∣ k) (hm : k ≤ 2^m) :
    ((∏ p : NilpotentOddComparison.Primes k,
      (k.factorization p+1)*p.val^((k.factorization p)^3/8)) *
        k^(NilpotentOddComparison.omegaCount k+1))^8 ≤
      2^(m*(NilpotentOddComparison.omegaCount k)^2+8*m+8*m*(NilpotentOddComparison.omegaCount k+1)) := by
  let A := NilpotentOddComparison.omegaCount k
  rw [mul_pow,pow_add (2:ℕ) (m*(NilpotentOddComparison.omegaCount k)^2+8*m)]
  apply Nat.mul_le_mul (NilpotentOddComparison.prod_power_upper hk0 hk hm)
  rw [← pow_mul]
  change k^((A+1)*8) ≤ 2^(8*m*(A+1))
  have H := Nat.pow_le_pow_left hm ((A+1)*8)
  rwa [← pow_mul, show m*((A+1)*8)=8*m*(A+1) by ring] at H


private theorem primeQ_scaled (m : ℕ) (hm : 47 ≤ m) :
    2809*m^3+35616*m^2+112896*m < 56448*expo (largeRank m) (lowRank m) := by
  by_cases heq : m=47
  · subst m
    decide
  let t := m/3-16
  let r := m%3
  have he : m=3*(t+16)+r := by dsimp [t,r]; omega
  have hr : r<3 := by dsimp [r]; omega
  have hn : lowRank m = t+16 := by unfold lowRank; omega
  have hv : largeRank m = 2*(t+16)+r := by
    change m-lowRank m = _
    rw [hn]
    omega
  rw [hn,hv,he]
  unfold expo
  have cases_r : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases cases_r with h|h|h
  · rw [h]
    try simp only [Nat.add_zero]
    have hc : (2*(t+16)+0)*(2*(t+16)+0+1) =
        2*((2*(t+16)+1)*(t+16)) := by ring
    have ht : (2*(t+16)+0 : ℕ)*(2*(t+16)+0+1)/2 =
        (2*(t+16)+1)*(t+16) := by omega
    try simp only [Nat.add_zero] at ht
    rw [ht]
    have hx : (2*(t+16)+1)*(t+16) =
        (t+16)+(2*t^2+64*t+512) := by ring
    rw [hx, Nat.add_sub_cancel_left]
    have he' : (t+16)*(2*t^2+64*t+512) =
        (2*(t+16)+0)*(2*(t+16)+0) +
          (7168+1408*t+92*t^2+2*t^3) := by ring
    try simp only [Nat.add_zero] at he'
    rw [he', Nat.add_sub_cancel_left]
    have hf : 56448*(7168+1408*t+92*t^2+2*t^3) =
        2809*(3*(t+16)+0)^3+35616*(3*(t+16)+0)^2+112896*(3*(t+16)+0) +
        (6488064+10635264*t+1232208*t^2+37053*t^3) := by ring
    try simp only [Nat.add_zero] at hf
    rw [hf]
    omega
  · rw [h]
    try simp only [Nat.add_zero]
    have hc : (2*(t+16)+1)*(2*(t+16)+1+1) =
        2*((2*(t+16)+1)*(t+17)) := by ring
    have ht : (2*(t+16)+1 : ℕ)*(2*(t+16)+1+1)/2 =
        (2*(t+16)+1)*(t+17) := by omega
    try simp only [Nat.add_zero] at ht
    rw [ht]
    have hx : (2*(t+16)+1)*(t+17) =
        (t+16)+(2*t^2+66*t+545) := by ring
    rw [hx, Nat.add_sub_cancel_left]
    have he' : (t+16)*(2*t^2+66*t+545) =
        (2*(t+16)+1)*(2*(t+16)+1) +
          (7631+1469*t+94*t^2+2*t^3) := by ring
    try simp only [Nat.add_zero] at he'
    rw [he', Nat.add_sub_cancel_left]
    have hf : 56448*(7631+1469*t+94*t^2+2*t^3) =
        2809*(3*(t+16)+1)^3+35616*(3*(t+16)+1)^2+112896*(3*(t+16)+1) +
        (9232727+11412639*t+1269261*t^2+37053*t^3) := by ring
    try simp only [Nat.add_zero] at hf
    rw [hf]
    omega
  · rw [h]
    try simp only [Nat.add_zero]
    have hc : (2*(t+16)+2)*(2*(t+16)+2+1) =
        2*((2*(t+16)+3)*(t+17)) := by ring
    have ht : (2*(t+16)+2 : ℕ)*(2*(t+16)+2+1)/2 =
        (2*(t+16)+3)*(t+17) := by omega
    try simp only [Nat.add_zero] at ht
    rw [ht]
    have hx : (2*(t+16)+3)*(t+17) =
        (t+16)+(2*t^2+68*t+579) := by ring
    rw [hx, Nat.add_sub_cancel_left]
    have he' : (t+16)*(2*t^2+68*t+579) =
        (2*(t+16)+2)*(2*(t+16)+2) +
          (8108+1531*t+96*t^2+2*t^3) := by ring
    try simp only [Nat.add_zero] at he'
    rw [he', Nat.add_sub_cancel_left]
    have hf : 56448*(8108+1531*t+96*t^2+2*t^3) =
        2809*(3*(t+16)+2)^3+35616*(3*(t+16)+2)^2+112896*(3*(t+16)+2) +
        (11870584+12195900*t+1306314*t^2+37053*t^3) := by ring
    try simp only [Nat.add_zero] at hf
    rw [hf]
    omega

theorem primeQ_expo {m A : ℕ} (hm : 47 ≤ m) (hr : 84*A ≤ 53*m) :
    m*A^2+8*m+8*m*(A+1) < 8*expo (largeRank m) (lowRank m) := by
  have hsq : 7056*(A*A) ≤ 2809*(m*m) := by
    convert (Nat.mul_le_mul hr hr) using 1 <;> ring
  have hsq' := Nat.mul_le_mul_left m hsq
  have hlin' := Nat.mul_le_mul_left (672*m) hr
  have hlin : 56448*m*A ≤ 35616*m*m := by
    convert hlin' using 1 <;> ring
  have hh : 7056*(m*A^2+8*m+8*m*(A+1)) ≤ 2809*m^3+35616*m^2+112896*m := calc
    _ = (m*(7056*(A*A)) + 56448*m*A) + 112896*m := by ring
    _ ≤ (m*(2809*(m*m)) + 35616*m*m) + 112896*m :=
      Nat.add_le_add_right (Nat.add_le_add hsq' hlin) _
    _ = _ := by ring
  have hE := hh.trans_lt (primeQ_scaled m hm)
  omega

/-- Actual odd soluble families with fixed Fitting order and prime quotient.
The quotient may share a prime with the Fitting subgroup. -/
theorem strict_primeFitting {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsSolvable (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i=j)
    {k q m : ℕ} (hqp : q.Prime) (hkOdd : ¬2 ∣ k) (hm : k ≤ 2^m) (h47 : 47 ≤ m)
    (hk : ∀ i, Nat.card (SolubleFitting.fitting (G := G i)) = k)
    (hq : ∀ i, Nat.card (G i ⧸ SolubleFitting.fitting (G := G i)) = q) :
    Finite I ∧ Nat.card I < Nat.card (DyadicTypes m) := by
  have hk0 : k ≠ 0 := fun h => hkOdd (h.symm ▸ dvd_zero 2)
  obtain ⟨hf,hb⟩ := primeQ_bound G different hk0 hqp hk hq
  have hratio := ratio53 (p := 3) (by decide) ((NilpotentOddComparison.omega_bound hk0 hkOdd).trans hm)
  have hExpo := primeQ_expo h47 hratio
  have h := (power8_primeQ hk0 hkOdd hm).trans_lt
    ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr hExpo)
  have hh : ((∏ p : NilpotentOddComparison.Primes k,
      (k.factorization p+1)*p.val^((k.factorization p)^3/8)) *
        k^(NilpotentOddComparison.omegaCount k+1))^8 <
          (2^expo (largeRank m) (lowRank m))^8 := by
    rw [← pow_mul, Nat.mul_comm _ 8]
    exact h
  have hlt := (Nat.pow_lt_pow_iff_left (by decide : 8 ≠ 0)).mp hh
  exact ⟨hf,hb.trans_lt (hlt.trans_le (Higman.higman_exp_lower (rankEmb m)))⟩

private theorem primeQ_scaled_spare (m : ℕ) (hm : 48 ≤ m) :
    2809*m^3+35616*m^2+169344*m < 56448*expo (largeRank m) (lowRank m) := by
  let t := m/3-16
  let r := m%3
  have he : m=3*(t+16)+r := by dsimp [t,r]; omega
  have hr : r<3 := by dsimp [r]; omega
  have hn : lowRank m = t+16 := by unfold lowRank; omega
  have hv : largeRank m = 2*(t+16)+r := by
    change m-lowRank m = _
    rw [hn]
    omega
  rw [hn,hv,he]
  unfold expo
  have cases_r : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases cases_r with h|h|h
  · rw [h]
    try simp only [Nat.add_zero]
    have hc : (2*(t+16)+0)*(2*(t+16)+0+1) =
        2*((2*(t+16)+1)*(t+16)) := by ring
    have ht : (2*(t+16)+0 : ℕ)*(2*(t+16)+0+1)/2 =
        (2*(t+16)+1)*(t+16) := by omega
    try simp only [Nat.add_zero] at ht
    rw [ht]
    have hx : (2*(t+16)+1)*(t+16) =
        (t+16)+(2*t^2+64*t+512) := by ring
    rw [hx, Nat.add_sub_cancel_left]
    have he' : (t+16)*(2*t^2+64*t+512) =
        (2*(t+16)+0)*(2*(t+16)+0) +
          (7168+1408*t+92*t^2+2*t^3) := by ring
    try simp only [Nat.add_zero] at he'
    rw [he', Nat.add_sub_cancel_left]
    have hf : 56448*(7168+1408*t+92*t^2+2*t^3) =
        2809*(3*(t+16)+0)^3+35616*(3*(t+16)+0)^2+169344*(3*(t+16)+0) +
        (3778560+10465920*t+1232208*t^2+37053*t^3) := by ring
    try simp only [Nat.add_zero] at hf
    rw [hf]
    omega
  · rw [h]
    try simp only [Nat.add_zero]
    have hc : (2*(t+16)+1)*(2*(t+16)+1+1) =
        2*((2*(t+16)+1)*(t+17)) := by ring
    have ht : (2*(t+16)+1 : ℕ)*(2*(t+16)+1+1)/2 =
        (2*(t+16)+1)*(t+17) := by omega
    try simp only [Nat.add_zero] at ht
    rw [ht]
    have hx : (2*(t+16)+1)*(t+17) =
        (t+16)+(2*t^2+66*t+545) := by ring
    rw [hx, Nat.add_sub_cancel_left]
    have he' : (t+16)*(2*t^2+66*t+545) =
        (2*(t+16)+1)*(2*(t+16)+1) +
          (7631+1469*t+94*t^2+2*t^3) := by ring
    try simp only [Nat.add_zero] at he'
    rw [he', Nat.add_sub_cancel_left]
    have hf : 56448*(7631+1469*t+94*t^2+2*t^3) =
        2809*(3*(t+16)+1)^3+35616*(3*(t+16)+1)^2+169344*(3*(t+16)+1) +
        (6466775+11243295*t+1269261*t^2+37053*t^3) := by ring
    try simp only [Nat.add_zero] at hf
    rw [hf]
    omega
  · rw [h]
    try simp only [Nat.add_zero]
    have hc : (2*(t+16)+2)*(2*(t+16)+2+1) =
        2*((2*(t+16)+3)*(t+17)) := by ring
    have ht : (2*(t+16)+2 : ℕ)*(2*(t+16)+2+1)/2 =
        (2*(t+16)+3)*(t+17) := by omega
    try simp only [Nat.add_zero] at ht
    rw [ht]
    have hx : (2*(t+16)+3)*(t+17) =
        (t+16)+(2*t^2+68*t+579) := by ring
    rw [hx, Nat.add_sub_cancel_left]
    have he' : (t+16)*(2*t^2+68*t+579) =
        (2*(t+16)+2)*(2*(t+16)+2) +
          (8108+1531*t+96*t^2+2*t^3) := by ring
    try simp only [Nat.add_zero] at he'
    rw [he', Nat.add_sub_cancel_left]
    have hf : 56448*(8108+1531*t+96*t^2+2*t^3) =
        2809*(3*(t+16)+2)^3+35616*(3*(t+16)+2)^2+169344*(3*(t+16)+2) +
        (9048184+12026556*t+1306314*t^2+37053*t^3) := by ring
    try simp only [Nat.add_zero] at hf
    rw [hf]
    omega

theorem primeQ_expo_spare {m A : ℕ} (hm : 48 ≤ m) (hr : 84*A ≤ 53*m) :
    m*A^2+8*m+8*m*(A+1)+8*m < 8*expo (largeRank m) (lowRank m) := by
  have hsq : 7056*(A*A) ≤ 2809*(m*m) := by
    convert (Nat.mul_le_mul hr hr) using 1 <;> ring
  have hsq' := Nat.mul_le_mul_left m hsq
  have hlin' := Nat.mul_le_mul_left (672*m) hr
  have hlin : 56448*m*A ≤ 35616*m*m := by
    convert hlin' using 1 <;> ring
  have hh : 7056*(m*A^2+8*m+8*m*(A+1)+8*m) ≤ 2809*m^3+35616*m^2+169344*m := calc
    _ = (m*(7056*(A*A)) + 56448*m*A) + 169344*m := by ring
    _ ≤ (m*(2809*(m*m)) + 35616*m*m) + 169344*m :=
      Nat.add_le_add_right (Nat.add_le_add hsq' hlin) _
    _ = _ := by ring
  have hE := hh.trans_lt (primeQ_scaled_spare m hm)
  omega


theorem strict_prime_index {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsSolvable (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i=j)
    {n m : ℕ} (hn : ¬ 2 ∣ n) (hNm : n ≤ 2^m) (h48 : 48 ≤ m)
    (hcard : ∀ i, Nat.card (G i) = n)
    (prime_index : ∀ i, (Nat.card (G i ⧸ SolubleFitting.fitting (G := G i))).Prime) :
    Finite I ∧ Nat.card I < Nat.card (DyadicTypes m) := by
  classical
  let K (i : I) := SolubleFitting.fitting (G := G i)
  let Q (i : I) := G i ⧸ K i
  have hfac (i : I) : n = Nat.card (Q i) * Nat.card (K i) :=
    (hcard i).symm.trans (Subgroup.card_eq_card_quotient_mul_card_subgroup _)
  let j (i : I) : Fin n := ⟨Nat.card (Q i)-1, by
    have hp := (prime_index i).pos
    have hk : 1 ≤ Nat.card (K i) := Nat.card_pos
    have hm := Nat.mul_le_mul_left (Nat.card (Q i)) hk
    rw [mul_one,← hfac] at hm
    omega⟩
  let F (a : Fin n) := {i : I // j i = a}
  let E := expo (largeRank m) (lowRank m)
  have hE : m ≤ E := by
    have he := primeQ_expo_spare (A := 0) h48 (by simp)
    omega
  have H (a : Fin n) : Finite (F a) ∧ Nat.card (F a) < 2^(E-m) := by
    by_cases h : IsEmpty (F a)
    · let _ := h
      exact ⟨inferInstance,by simp [Nat.pow_pos (by decide : 0 < 2)]⟩
    let i₀ : F a := Classical.choice (not_isEmpty_iff.mp h)
    let q := Nat.card (Q i₀.val)
    let k := Nat.card (K i₀.val)
    have qp : q.Prime := prime_index _
    have k0 : k ≠ 0 := Nat.card_pos.ne'
    have kOdd : ¬2 ∣ k := by
      intro hh
      apply hn
      rw [hfac i₀.val]
      exact dvd_mul_of_dvd_right hh _
    have kM : k ≤ 2^m := by
      have hh := Nat.mul_le_mul_right k (show 1 ≤ q from qp.pos)
      rw [one_mul, ← hfac i₀.val] at hh
      exact hh.trans hNm
    have eqQ (i : F a) : Nat.card (Q i.val) = q := by
      have he : j i.val = j i₀.val := i.property.trans i₀.property.symm
      have hh : Nat.card (Q i.val)-1 = q-1 := congrArg Fin.val he
      have h1 : 1 ≤ Nat.card (Q i.val) := (prime_index i.val).pos
      have h2 : 1 ≤ q := qp.pos
      rw [← Nat.sub_add_cancel h1, hh, Nat.sub_add_cancel h2]
    have eqK (i : F a) : Nat.card (K i.val) = k := by
      apply Nat.eq_of_mul_eq_mul_left qp.pos
      rw [← eqQ i, ← hfac i, eqQ i, ← hfac i₀.val]
    obtain ⟨hf,hb⟩ := primeQ_bound (fun i : F a => G i.val)
      (fun he => Subtype.ext (different he)) k0 qp eqK eqQ
    have hr := ratio53 (p := 3) (by decide) ((NilpotentOddComparison.omega_bound k0 kOdd).trans kM)
    have hExp := primeQ_expo_spare h48 hr
    have hpow :
        ((∏ p : NilpotentOddComparison.Primes k,
          (k.factorization p+1)*p.val^((k.factorization p)^3/8)) *
            k^(NilpotentOddComparison.omegaCount k+1))^8 < (2^(E-m))^8 := by
      apply (power8_primeQ k0 kOdd kM).trans_lt
      rw [← pow_mul]
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
      change m * NilpotentOddComparison.omegaCount k ^ 2 + 8 * m +
        8 * m * (NilpotentOddComparison.omegaCount k + 1) + 8*m < 8*E at hExp
      omega
    exact ⟨hf,hb.trans_lt ((Nat.pow_lt_pow_iff_left (by decide : 8 ≠ 0)).mp hpow)⟩
  let _ : ∀ a, Finite (F a) := fun a => (H a).1
  have npos : 0 < n := Nat.pos_of_ne_zero (fun h => hn (h.symm ▸ dvd_zero 2))
  refine ⟨Finite.of_equiv _ (Equiv.sigmaFiberEquiv j),?_⟩
  have hsum : Nat.card I = ∑ a, Nat.card (F a) := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv j).symm
  have hstrict : (∑ a : Fin n, Nat.card (F a)) < ∑ _a : Fin n, 2^(E-m) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0,npos⟩,Finset.mem_univ _⟩ (fun a _ => (H a).2)
  have hx : (∑ _a : Fin n, 2^(E-m)) ≤ 2^E := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc
      n * 2^(E-m) ≤ 2^m*2^(E-m) := Nat.mul_le_mul_right _ hNm
      _ = 2^E := by rw [← pow_add,Nat.add_comm m,Nat.sub_add_cancel hE]
  exact (hsum ▸ hstrict).trans_le (hx.trans (Higman.higman_exp_lower (rankEmb m)))

end PrimeFittingComparison
