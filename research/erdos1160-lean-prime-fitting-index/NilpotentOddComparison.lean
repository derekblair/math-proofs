import PrimePowerComparison

namespace NilpotentOddComparison
open scoped BigOperators

abbrev Primes (n : ℕ) := (n.primeFactors : Type)

noncomputable def S (n : ℕ) {G : Type*} [Group G] (p : Primes n) : Sylow p.val G :=
  Sylow.nonempty.some

noncomputable def sylowProduct (n : ℕ) {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hc : Nat.card G = n) : (∀ p : Primes n, S n (G := G) p) ≃* G := by
  subst n
  let e := Sylow.directProductOfNormal (G := G) (fun P => inferInstance)
  refine (MulEquiv.piCongrRight fun p : Primes (Nat.card G) => ?_).trans e
  let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let _ : Unique (Sylow p.val G) := Sylow.unique_of_normal (S _ p) inferInstance
  have sub : Subsingleton (Sylow p.val G) := inferInstance
  let P := S (Nat.card G) (G := G) p
  have hev : (∀ Q : Sylow p.val G, Q) ≃* P := {
    toFun := fun f => f P
    invFun := fun x Q => (Subsingleton.elim P Q) ▸ x
    left_inv := by intro f; funext Q; have hQ : Q = P := Subsingleton.elim _ _; subst Q; rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  exact hev.symm

def typeSetoid {I : Type*} (G : I → Type*) [∀ i, Group (G i)] : Setoid I where
  r i j := Nonempty (G i ≃* G j)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

theorem sylowTypeBound
    (n : ℕ) {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsNilpotent (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (hc : ∀ i, Nat.card (G i) = n) :
    Finite I ∧ Nat.card I ≤ ∏ p : Primes n,
      (n.factorization p+1)*p.val^((n.factorization p)^3/8) := by
  classical
  let H (p : Primes n) (i : I) := (S n (G := G i) p : Type _)
  let D (p : Primes n) := typeSetoid (H p)
  let T (p : Primes n) := Quotient (D p)
  let q (p : Primes n) (i : I) : T p := Quotient.mk (D p) i
  have cb (p : Primes n) : Finite (T p) ∧ Nat.card (T p) ≤
      (n.factorization p+1)*p.val^((n.factorization p)^3/8) := by
    let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    apply PrimePowerComparison.allRank (n.factorization p) (fun j : T p => H p j.out)
    · intro j k he
      have hh : q p j.out = q p k.out := Quotient.sound he
      simpa only [q, Quotient.out_eq'] using hh
    · intro j
      change Nat.card (S n (G := G j.out) p : Type _) = _
      rw [Sylow.card_eq_multiplicity, hc]
  let _ : ∀ p, Finite (T p) := fun p => (cb p).1
  have hinj : Function.Injective (fun i p => q p i) := by
    intro i j hh
    have isos (p : Primes n) : Nonempty (H p i ≃* H p j) :=
      Quotient.exact (congrFun hh p)
    let ee := MulEquiv.piCongrRight (fun p => (isos p).some)
    exact different ⟨(sylowProduct n (hc i)).symm.trans (ee.trans (sylowProduct n (hc j)))⟩
  refine ⟨Finite.of_injective _ hinj, ?_⟩
  calc
    Nat.card I ≤ Nat.card (∀ p, T p) := Nat.card_le_card_of_injective _ hinj
    _ = ∏ p, Nat.card (T p) := Nat.card_pi
    _ ≤ _ := Finset.prod_le_prod fun p _ => (cb p).2


def omegaCount (n : ℕ) : ℕ := ∑ p : Primes n, n.factorization p

theorem prime_ge_three {n : ℕ} (hn : ¬ 2 ∣ n) (p : Primes n) : 3 ≤ p.val := by
  have h := Nat.mem_primeFactors.mp p.property
  have hp := h.1.two_le
  by_contra! hh
  have h2 : p.val = 2 := by omega
  exact hn (h2 ▸ h.2.1)

theorem omega_bound {n : ℕ} (h0 : n ≠ 0) (hn : ¬ 2 ∣ n) : 3^omegaCount n ≤ n := by
  unfold omegaCount
  rw [← Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p : Primes n, p.val ^ n.factorization p :=
      Finset.prod_le_prod fun p _ => Nat.pow_le_pow_left (prime_ge_three hn p) _
    _ = n := (Nat.prod_primeFactors_coe_pow_factorization h0).symm

theorem prod_power_upper {n m : ℕ} (h0 : n ≠ 0) (hn : ¬ 2 ∣ n) (hm : n ≤ 2^m) :
    (∏ p : Primes n, (n.factorization p+1)*p.val^((n.factorization p)^3/8))^8 ≤
      2^(m*omegaCount n^2+8*m) := by
  let A := omegaCount n
  have hA : A ≤ m := by
    have hr := PrimePowerComparison.ratio53 (p := 3) (by decide) ((omega_bound h0 hn).trans hm)
    change 84*A ≤ 53*m at hr
    omega
  have hpA (p : Primes n) : n.factorization p ≤ A :=
    Finset.single_le_sum (f := fun p : Primes n => n.factorization p.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hpn (p : Primes n) :
    (p.val^((n.factorization p)^3/8))^8 ≤ (p.val^(n.factorization p))^(A^2) := by
    rw [← pow_mul, ← pow_mul]
    apply Nat.pow_le_pow_right (by have := prime_ge_three hn p; omega)
    let a := n.factorization p
    have ha : a ≤ A := hpA p
    have h1 : a^3 = a*(a*a) := by ring
    have h2 : a^3 ≤ a*A^2 := by
      rw [h1, pow_two]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha ha)
    change (a^3/8)*8 ≤ a*A^2
    omega
  rw [← Finset.prod_pow]
  calc
    (∏ p : Primes n, ((n.factorization p+1)*p.val^((n.factorization p)^3/8))^8)
      ≤ ∏ p : Primes n, (2^((n.factorization p)*8)) * ((p.val^(n.factorization p))^(A^2)) := by
        apply Finset.prod_le_prod
        intro p _
        rw [mul_pow, pow_mul]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (PrimePowerComparison.succ_le_two _) _) (hpn p)
    _ = (2^(A*8))*(n^(A^2)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, Finset.prod_pow,
        ← Nat.prod_primeFactors_coe_pow_factorization h0]
      rfl
    _ ≤ 2^(m*8) * (2^m)^(A^2) := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right 8 hA))
      (Nat.pow_le_pow_left hm _)
    _ = _ := by rw [← pow_mul, ← pow_add, mul_comm m 8, add_comm]


theorem oddNilpotentComparison {n m : ℕ}
    (hn : ¬ 2 ∣ n) (hm : n ≤ 2^m) (h21 : 21 ≤ m)
    {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsNilpotent (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (hc : ∀ i, Nat.card (G i) = n) :
    Finite I ∧ Nat.card I < Nat.card (PrimePowerComparison.DyadicTypes m) := by
  obtain ⟨hf,hb⟩ := sylowTypeBound n G different hc
  have h0 : n ≠ 0 := fun h => hn (h.symm ▸ dvd_zero 2)
  have hratio := (omega_bound h0 hn).trans hm
  have hExpo := PrimePowerComparison.expo_strict (p := 3) (by decide) hratio h21
  have h := (prod_power_upper h0 hn hm).trans_lt
    ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr hExpo)
  have hh : (∏ p : Primes n, (n.factorization p+1)*p.val^((n.factorization p)^3/8))^8 <
      (2^PrimePowerComparison.expo (PrimePowerComparison.largeRank m)
        (PrimePowerComparison.lowRank m))^8 := by
    rw [← pow_mul, Nat.mul_comm _ 8]
    exact h
  have hlt := (Nat.pow_lt_pow_iff_left (by decide : 8 ≠ 0)).mp hh
  exact ⟨hf,hb.trans_lt (hlt.trans_le (Higman.higman_exp_lower (PrimePowerComparison.rankEmb m)))⟩

end NilpotentOddComparison
