import PrimeFittingComparison

namespace CompositeFittingComparison
open scoped BigOperators
open PrimePowerComparison

def Ω (n : ℕ) := n.primeFactorsList.length

theorem omega_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Ω (m*n) = Ω m+Ω n := by
  exact ((Nat.perm_primeFactorsList_mul hm hn).length_eq).trans (List.length_append)

theorem prime_omega {n : ℕ} (hp : n.Prime) : Ω n=1 := by
  simp [Ω,Nat.primeFactorsList_prime hp]

theorem prime_of_omega_eq_one {n : ℕ} (h : Ω n=1) : n.Prime := by
  have hn : n ≠ 0 := by intro e; subst n; simp [Ω] at h
  cases he : n.primeFactorsList with
  | nil => simp [Ω,he] at h
  | cons x xs =>
    have hxs : xs=[] := by
      simpa [Ω,he] using h
    subst xs
    have hn' := Nat.prod_primeFactorsList hn
    rw [he] at hn'
    have hx : x=n := by simpa using hn'
    rw [← hx]
    exact Nat.prime_of_mem_primeFactorsList (n := n) (by rw [he]; exact List.mem_cons_self)

theorem same_prime_type {G H : Type*} [Group G] [Group H] {p : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p) (hH : Nat.card H = p) : Nonempty (G ≃* H) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let eG := zmodCyclicMulEquiv (isCyclic_of_prime_card hG)
  let eH := zmodCyclicMulEquiv (isCyclic_of_prime_card hH)
  let e : Multiplicative (ZMod (Nat.card G)) ≃* Multiplicative (ZMod (Nat.card H)) :=
    hH.symm ▸ hG ▸ MulEquiv.refl _
  exact ⟨eG.symm.trans (e.trans eH)⟩

theorem exact_two_prime_count {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsSolvable (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i=j)
    {n : ℕ} (h2 : Ω n = 2) (hc : ∀ i, Nat.card (G i) = n) :
    Finite I ∧ Nat.card I ≤ n^3 := by
  classical
  have h0 : n ≠ 0 := by intro e; subst n; simp [Ω] at h2
  obtain ⟨hfin⟩ : Nonempty (Finite I) := ⟨CoprimeFitting.finite_same_card n G different hc h0⟩
  let _ := hfin
  have hpq (i : I) : ∃ (K : Subgroup (G i)) (hK : K.Normal),
      letI := hK; (Nat.card (G i ⧸ K)).Prime := by
    have hn : n≠1 := by intro e; subst n; simp [Ω] at h2
    have ht : 1 < Nat.card (G i) := by rw [hc]; omega
    let _ : Nontrivial (G i) := Finite.one_lt_card_iff_nontrivial.mp ht
    exact SolublePresentation.exists_prime_quotient
  choose K hK hp using hpq
  let _ : ∀ i, (K i).Normal := hK
  let Q (i : I) := G i ⧸ K i
  have hp' (i : I) : (Nat.card (Q i)).Prime := hp i
  have hfac (i : I) : n = Nat.card (Q i) * Nat.card (K i) :=
    (hc i).symm.trans (Subgroup.card_eq_card_quotient_mul_card_subgroup _)
  have hKp (i : I) : (Nat.card (K i)).Prime := by
    apply prime_of_omega_eq_one
    have hh := omega_mul (hp' i).ne_zero (Nat.card_pos.ne' : Nat.card (K i) ≠ 0)
    rw [← hfac, h2, prime_omega (hp' i)] at hh
    omega
  let j (i : I) : Fin n := ⟨Nat.card (Q i)-1, by
    have hm := Nat.mul_le_mul_left (Nat.card (Q i)) (Nat.card_pos : 1 ≤ Nat.card (K i))
    change Nat.card (Q i)*1 ≤ Nat.card (Q i)*Nat.card (K i) at hm
    rw [mul_one,← hfac] at hm
    have hpos := (hp' i).pos
    omega⟩
  let F (a : Fin n) := {i : I // j i = a}
  have H (a : Fin n) : Nat.card (F a) ≤ n^2 := by
    by_cases h : IsEmpty (F a)
    · let _ := h
      simp
    let o : F a := Classical.choice (not_isEmpty_iff.mp h)
    let q := Nat.card (Q o.val)
    let p := Nat.card (K o.val)
    have qP : q.Prime := hp' _
    have pP : p.Prime := hKp _
    have eqQ (i : F a) : Nat.card (Q i.val) = q := by
      have he : j i.val = j o.val := i.property.trans o.property.symm
      have hh : Nat.card (Q i.val)-1 = q-1 := congrArg Fin.val he
      have h1 : 1 ≤ Nat.card (Q i.val) := (hp' i.val).pos
      have h2 : 1 ≤ q := qP.pos
      rw [← Nat.sub_add_cancel h1,hh,Nat.sub_add_cancel h2]
    have eqK (i : F a) : Nat.card (K i.val) = p := by
      apply Nat.eq_of_mul_eq_mul_left qP.pos
      rw [← eqQ i,← hfac i,eqQ i,← hfac o.val]
    have hN (i : F a) :
        ∃ f : G i.val →* Q o.val, Function.Surjective f ∧ Nonempty (K o.val ≃* f.ker) := by
      obtain ⟨e⟩ := same_prime_type qP (eqQ i) (rfl : Nat.card (Q o.val)=q)
      obtain ⟨eK⟩ := same_prime_type pP (rfl : Nat.card (K o.val)=p) (eqK i)
      let f := e.toMonoidHom.comp (QuotientGroup.mk' (K i.val))
      have hf : f.ker = K i.val := by
        rw [MonoidHom.ker_comp_of_injective _ _ e.injective,QuotientGroup.ker_mk']
      exact ⟨f,e.surjective.comp (QuotientGroup.mk'_surjective _),
        ⟨eK.trans (MulEquiv.subgroupCongr hf.symm)⟩⟩
    obtain ⟨_,hb⟩ := SolublePresentation.fixed_soluble_quotient_count
      (fun i : F a => G i.val) (fun he => Subtype.ext (different he)) hN
    have eq1 : (Nat.card (Q o.val)).primeFactorsList.length = 1 := prime_omega qP
    have eK : Nat.card (K o.val) = p := rfl
    have hAu := CoprimeFitting.card_aut_soluble (N := K o.val)
    have eq2 : (Nat.card (K o.val)).primeFactorsList.length = 1 := prime_omega pP
    rw [eq2,pow_one,eK] at hAu
    rw [eq1,eK] at hb
    simp only [pow_one, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hb
    have hpn : p ≤ n := by
      have hh := Nat.mul_le_mul_right p qP.pos
      change 1*p ≤ q*p at hh
      rw [one_mul,← hfac o.val] at hh
      exact hh
    exact hb.trans ((Nat.mul_le_mul_right p hAu).trans (by rw [pow_two]; exact Nat.mul_le_mul hpn hpn))
  refine ⟨hfin,?_⟩
  calc
    Nat.card I = ∑ a, Nat.card (F a) := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv j).symm
    _ ≤ ∑ _ : Fin n, n^2 := Finset.sum_le_sum fun a _ => H a
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change n*n^2=n^3
      ring


theorem two_or_prime_count {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsSolvable (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i=j)
    {n : ℕ} (hlo : 1 ≤ Ω n) (hhi : Ω n ≤ 2) (hc : ∀ i, Nat.card (G i) = n) :
    Finite I ∧ Nat.card I ≤ n^3 := by
  by_cases h : Ω n = 2
  · exact exact_two_prime_count G different h hc
  have hp := prime_of_omega_eq_one (show Ω n=1 by omega)
  have hsub : Subsingleton I :=
    ⟨fun i j => different (same_prime_type hp (hc i) (hc j))⟩
  let _ := hsub
  refine ⟨inferInstance, (Finite.card_le_one_iff_subsingleton.mpr hsub).trans ?_⟩
  have hp3 : 0<n^3 := pow_pos hp.pos _
  omega

theorem fitting_two_bound {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsSolvable (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i=j)
    {k q : ℕ} (hk0 : k ≠ 0) (hq0 : q ≠ 0) (hlo : 1 ≤ Ω q) (hhi : Ω q ≤ 2)
    (hk : ∀ i, Nat.card (SolubleFitting.fitting (G := G i)) = k)
    (hq : ∀ i, Nat.card (G i ⧸ SolubleFitting.fitting (G := G i)) = q) :
    Finite I ∧ Nat.card I ≤ (∏ p : NilpotentOddComparison.Primes k,
      (k.factorization p+1)*p.val^((k.factorization p)^3/8)) * q^3 *
      k^(2*NilpotentOddComparison.omegaCount k+3) := by
  classical
  let Q (i : I) := G i ⧸ SolubleFitting.fitting (G := G i)
  let t := NilpotentOddComparison.typeSetoid Q
  let J := Quotient t
  let map : I → J := Quotient.mk t
  have dj : ∀ {i j : J}, Nonempty (Q i.out ≃* Q j.out) → i=j := by
    intro i j h
    have hh : map i.out = map j.out := Quotient.sound h
    simpa only [map,Quotient.out_eq'] using hh
  obtain ⟨_,hJ⟩ := two_or_prime_count (fun j : J => Q j.out) dj hlo hhi (fun j => hq j.out)
  obtain ⟨_,hf,hb⟩ := CoprimeFitting.fitting_partition_sylow_bound G different k q hk0 hq0 hk hq
  have hE : Ω k*Ω q+CoprimeFitting.relatorCharge k q ≤ 2*NilpotentOddComparison.omegaCount k+3 := by
    have h1 : Ω k*Ω q ≤ Ω k*2 := Nat.mul_le_mul_left _ hhi
    have h2 : CoprimeFitting.relatorCharge k q ≤ 3 := by
      unfold CoprimeFitting.relatorCharge
      change (if k.Coprime q then 0 else Ω q*(Ω q+1)/2) ≤ 3
      have hm := Nat.mul_le_mul hhi (Nat.add_le_add_right hhi 1)
      split <;> omega
    rw [PrimeFittingComparison.omega_eq, mul_comm 2]
    exact Nat.add_le_add h1 h2
  refine ⟨hf,hb.trans ?_⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hJ)
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hk0) hE)

private theorem fitting_two_power {k q m : ℕ}
    (hk0 : k ≠ 0) (hk : ¬2 ∣ k) (hkm : k ≤ 2^m) (hqm : q ≤ 2^m) :
    ((∏ p : NilpotentOddComparison.Primes k, (k.factorization p+1)*p.val^((k.factorization p)^3/8)) *
      q^3 * k^(2*NilpotentOddComparison.omegaCount k+3))^8 ≤
      2^(m*(NilpotentOddComparison.omegaCount k)^2+16*m*NilpotentOddComparison.omegaCount k+56*m) := by
  let A := NilpotentOddComparison.omegaCount k
  rw [mul_pow,mul_pow]
  have hf := NilpotentOddComparison.prod_power_upper hk0 hk hkm
  have hq : (q^3)^8 ≤ 2^(24*m) := by
    calc
      _ ≤ ((2^m)^3)^8 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hqm _) _
      _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hK : (k^(2*A+3))^8 ≤ 2^(8*m*(2*A+3)) := by
    calc
      _ ≤ ((2^m)^(2*A+3))^8 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hkm _) _
      _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  calc
    _ ≤ 2^(m*A^2+8*m)*2^(24*m)*2^(8*m*(2*A+3)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hf hq) hK
    _ = _ := by rw [← pow_add,← pow_add]; congr 1; ring


set_option maxHeartbeats 1000000 in
private theorem two_scaled_spare (m : ℕ) (hm : 75 ≤ m) :
    2809*m^3+71232*m^2+451584*m < 56448*expo (largeRank m) (lowRank m) := by
  let t := m/3-25
  let r := m%3
  have he : m=3*(t+25)+r := by dsimp [t,r]; omega
  have hr : r<3 := by dsimp [r]; omega
  have hn : lowRank m = t+25 := by unfold lowRank; omega
  have hv : largeRank m = 2*(t+25)+r := by
    change m-lowRank m = _
    rw [hn]
    omega
  rw [hn,hv,he]
  unfold expo
  have cases_r : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases cases_r with h|h|h
  · rw [h]
    try simp only [Nat.add_zero]
    have hc : (2*(t+25)+0)*(2*(t+25)+0+1) =
        2*((2*(t+25)+1)*(t+25)) := by ring
    have ht : (2*(t+25)+0 : ℕ)*(2*(t+25)+0+1)/2 =
        (2*(t+25)+1)*(t+25) := by omega
    try simp only [Nat.add_zero] at ht
    rw [ht]
    have hx : (2*(t+25)+1)*(t+25) =
        (t+25)+(2*t^2+100*t+1250) := by ring
    rw [hx, Nat.add_sub_cancel_left]
    have he' : (t+25)*(2*t^2+100*t+1250) =
        (2*(t+25)+0)*(2*(t+25)+0) +
          (28750+3550*t+146*t^2+2*t^3) := by ring
    try simp only [Nat.add_zero] at he'
    rw [he', Nat.add_sub_cancel_left]
    have hf : 56448*(28750+3550*t+146*t^2+2*t^3) =
        2809*(3*(t+25)+0)^3+71232*(3*(t+25)+0)^2+451584*(3*(t+25)+0) +
        (3284325+24775623*t+1912095*t^2+37053*t^3) := by ring
    try simp only [Nat.add_zero] at hf
    rw [hf]
    omega
  · rw [h]
    try simp only [Nat.add_zero]
    have hc : (2*(t+25)+1)*(2*(t+25)+1+1) =
        2*((2*(t+25)+1)*(t+26)) := by ring
    have ht : (2*(t+25)+1 : ℕ)*(2*(t+25)+1+1)/2 =
        (2*(t+25)+1)*(t+26) := by omega
    try simp only [Nat.add_zero] at ht
    rw [ht]
    have hx : (2*(t+25)+1)*(t+26) =
        (t+25)+(2*t^2+102*t+1301) := by ring
    rw [hx, Nat.add_sub_cancel_left]
    have he' : (t+25)*(2*t^2+102*t+1301) =
        (2*(t+25)+1)*(2*(t+25)+1) +
          (29924+3647*t+148*t^2+2*t^3) := by ring
    try simp only [Nat.add_zero] at he'
    rw [he', Nat.add_sub_cancel_left]
    have hf : 56448*(29924+3647*t+148*t^2+2*t^3) =
        2809*(3*(t+25)+1)^3+71232*(3*(t+25)+1)^2+451584*(3*(t+25)+1) +
        (10309952+26006256*t+1949148*t^2+37053*t^3) := by ring
    try simp only [Nat.add_zero] at hf
    rw [hf]
    omega
  · rw [h]
    try simp only [Nat.add_zero]
    have hc : (2*(t+25)+2)*(2*(t+25)+2+1) =
        2*((2*(t+25)+3)*(t+26)) := by ring
    have ht : (2*(t+25)+2 : ℕ)*(2*(t+25)+2+1)/2 =
        (2*(t+25)+3)*(t+26) := by omega
    try simp only [Nat.add_zero] at ht
    rw [ht]
    have hx : (2*(t+25)+3)*(t+26) =
        (t+25)+(2*t^2+104*t+1353) := by ring
    rw [hx, Nat.add_sub_cancel_left]
    have he' : (t+25)*(2*t^2+104*t+1353) =
        (2*(t+25)+2)*(2*(t+25)+2) +
          (31121+3745*t+150*t^2+2*t^3) := by ring
    try simp only [Nat.add_zero] at he'
    rw [he', Nat.add_sub_cancel_left]
    have hf : 56448*(31121+3745*t+150*t^2+2*t^3) =
        2809*(3*(t+25)+2)^3+71232*(3*(t+25)+2)^2+451584*(3*(t+25)+2) +
        (17210515+27242775*t+1986201*t^2+37053*t^3) := by ring
    try simp only [Nat.add_zero] at hf
    rw [hf]
    omega

private theorem two_expo_spare {m A : ℕ} (hm : 75 ≤ m) (hr : 84*A ≤ 53*m) :
    m*A^2+16*m*A+56*m+8*m < 8*expo (largeRank m) (lowRank m) := by
  have hsq : 7056*(A*A) ≤ 2809*(m*m) := by
    convert (Nat.mul_le_mul hr hr) using 1 <;> ring
  have hsq' := Nat.mul_le_mul_left m hsq
  have hlin' := Nat.mul_le_mul_left (1344*m) hr
  have hlin : 112896*m*A ≤ 71232*m*m := by
    convert hlin' using 1 <;> ring
  have hh : 7056*(m*A^2+16*m*A+56*m+8*m) ≤ 2809*m^3+71232*m^2+451584*m := calc
    _ = (m*(7056*(A*A)) + 112896*m*A) + 451584*m := by ring
    _ ≤ (m*(2809*(m*m)) + 71232*m*m) + 451584*m :=
      Nat.add_le_add_right (Nat.add_le_add hsq' hlin) _
    _ = _ := by ring
  have hE := hh.trans_lt (two_scaled_spare m hm)
  omega
theorem strict_index_omega_at_most_two {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsSolvable (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i=j)
    {n m : ℕ} (hn : ¬ 2 ∣ n) (hNm : n ≤ 2^m) (h75 : 75 ≤ m)
    (hcard : ∀ i, Nat.card (G i) = n)
    (index_length : ∀ i, 1 ≤ Ω (Nat.card (G i ⧸ SolubleFitting.fitting (G := G i))) ∧
      Ω (Nat.card (G i ⧸ SolubleFitting.fitting (G := G i))) ≤ 2) :
    Finite I ∧ Nat.card I < Nat.card (DyadicTypes m) := by
  classical
  let K (i : I) := SolubleFitting.fitting (G := G i)
  let Q (i : I) := G i ⧸ K i
  have hfac (i : I) : n = Nat.card (Q i) * Nat.card (K i) :=
    (hcard i).symm.trans (Subgroup.card_eq_card_quotient_mul_card_subgroup _)
  let j (i : I) : Fin n := ⟨Nat.card (Q i)-1, by
    have hp := (Nat.card_pos : 0 < Nat.card (Q i))
    have hk : 1 ≤ Nat.card (K i) := Nat.card_pos
    have hm := Nat.mul_le_mul_left (Nat.card (Q i)) hk
    rw [mul_one,← hfac] at hm
    omega⟩
  let F (a : Fin n) := {i : I // j i = a}
  let E := expo (largeRank m) (lowRank m)
  have hE : m ≤ E := by
    have he := two_expo_spare (A := 0) h75 (by simp)
    omega
  have H (a : Fin n) : Finite (F a) ∧ Nat.card (F a) < 2^(E-m) := by
    by_cases h : IsEmpty (F a)
    · let _ := h
      exact ⟨inferInstance,by simp [Nat.pow_pos (by decide : 0 < 2)]⟩
    let i₀ : F a := Classical.choice (not_isEmpty_iff.mp h)
    let q := Nat.card (Q i₀.val)
    let k := Nat.card (K i₀.val)
    have qpos : 0 < q := Nat.card_pos
    have q0 : q ≠ 0 := qpos.ne'
    have qLen : 1 ≤ Ω q ∧ Ω q ≤ 2 := index_length _
    have k0 : k ≠ 0 := Nat.card_pos.ne'
    have kOdd : ¬2 ∣ k := by
      intro hh
      apply hn
      rw [hfac i₀.val]
      exact dvd_mul_of_dvd_right hh _
    have kM : k ≤ 2^m := by
      have hh := Nat.mul_le_mul_right k (show 1 ≤ q from qpos)
      rw [one_mul, ← hfac i₀.val] at hh
      exact hh.trans hNm
    have eqQ (i : F a) : Nat.card (Q i.val) = q := by
      have he : j i.val = j i₀.val := i.property.trans i₀.property.symm
      have hh : Nat.card (Q i.val)-1 = q-1 := congrArg Fin.val he
      have h1 : 1 ≤ Nat.card (Q i.val) := Nat.card_pos
      have h2 : 1 ≤ q := qpos
      rw [← Nat.sub_add_cancel h1, hh, Nat.sub_add_cancel h2]
    have eqK (i : F a) : Nat.card (K i.val) = k := by
      apply Nat.eq_of_mul_eq_mul_left qpos
      rw [← eqQ i, ← hfac i, eqQ i, ← hfac i₀.val]
    have qM : q ≤ 2^m := by
      have hh := Nat.mul_le_mul_left q (show 1 ≤ k from Nat.card_pos)
      rw [mul_one, ← hfac i₀.val] at hh
      exact hh.trans hNm
    obtain ⟨hf,hb⟩ := fitting_two_bound (fun i : F a => G i.val)
      (fun he => Subtype.ext (different he)) k0 q0 qLen.1 qLen.2 eqK eqQ
    have hr := ratio53 (p := 3) (by decide) ((NilpotentOddComparison.omega_bound k0 kOdd).trans kM)
    have hExp := two_expo_spare h75 hr
    have hpow :
        ((∏ p : NilpotentOddComparison.Primes k,
          (k.factorization p+1)*p.val^((k.factorization p)^3/8)) * q^3 *
            k^(2*NilpotentOddComparison.omegaCount k+3))^8 < (2^(E-m))^8 := by
      apply (fitting_two_power k0 kOdd kM qM).trans_lt
      rw [← pow_mul]
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
      change m * NilpotentOddComparison.omegaCount k ^ 2 +
        16*m*NilpotentOddComparison.omegaCount k+56*m+8*m < 8*E at hExp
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

end CompositeFittingComparison
