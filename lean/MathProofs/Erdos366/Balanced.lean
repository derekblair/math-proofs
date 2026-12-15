import MathProofs.Erdos366.Primes

/-!
# Small tables and balanced products for the large sweep

The two small coordinates only need primes up to the square root of
their largest possible value. For the much larger primorial used on the
predecessor, a product tree keeps the reduction depth logarithmic.
-/

namespace Erdos366

def clean (P n : ℕ) : Bool :=
  let g := n.gcd P
  Nat.beq (n.gcd (g * g)) g

theorem clean_iff {n D : ℕ} (hn : 0 < n) (h : n ≤ D ^ 2) :
    clean (primorial D) n = true ↔ Squarefree n := by
  let g := n.gcd (primorial D)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hs : Squarefree g := by
    unfold g
    rw [primorial_eq]
    exact (primeProduct_squarefree _ _).squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  change Nat.beq (n.gcd (g * g)) g = true ↔ _
  rw [Nat.beq_eq]
  constructor
  · intro he
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have hD := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      (show p ^ 2 ≤ D ^ 2 by rw [pow_two]; exact (Nat.le_of_dvd hn hd).trans h)
    have hp' : p ∣ primorial D := by
      rw [primorial_eq, dvd_primeProduct_iff hp]; exact ⟨hp.pos,hD⟩
    have hpg : p ∣ g := Nat.dvd_gcd ((dvd_mul_right p p).trans hd) hp'
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp
      (he ▸ Nat.dvd_gcd hd (mul_dvd_mul hpg hpg))
  · intro hs'
    let t := n.gcd (g*g)
    have ht : 0 < t := Nat.gcd_pos_of_pos_left _ hn
    apply Nat.dvd_antisymm _ (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_right g g))
    apply (Nat.factorization_prime_le_iff_dvd ht.ne' hg.ne').mp
    intro p hp
    by_cases hd : p ∣ t
    · have hpg : p ∣ g := by
        rcases hp.dvd_mul.mp (hd.trans (Nat.gcd_dvd_right _ _)) with h|h <;> exact h
      exact ((hs'.squarefree_of_dvd (Nat.gcd_dvd_left _ _)).natFactorization_le_one p).trans
        (hp.factorization_pos_of_dvd hg.ne' hpg)
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

def productTree (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => f (i+1)
  | k+1 => productTree f i k * productTree f (i+2^k) k

theorem productTree_eq (f : ℕ → ℕ) (i k : ℕ) :
    productTree f i k = ∏ n ∈ Finset.Ioc i (i+2^k), f n := by
  induction k generalizing i with
  | zero => simp [productTree]
  | succ k ih =>
    rw [productTree, ih, ih, ← Finset.prod_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc (Nat.le_add_right _ _) (Nat.le_add_right _ _), pow_succ,
      show i + 2^k + 2^k = i + 2^k * 2 by omega]

def sieveTail (P B n : ℕ) : ℕ :=
  if Nat.ble n B && Nat.beq (n.gcd P) 1 then n else 1

def sieve (P D B k : ℕ) : ℕ :=
  P * productTree (sieveTail P B) D k

theorem sieve_eq {P D B k : ℕ} (hp : P = primorial D) (hd : 0 < D) (hl : D ≤ B)
    (hh : B ≤ D ^ 2) (hk : B ≤ D + 2 ^ k) :
    sieve P D B k = primorial B := by
  unfold sieve
  have mem (n) (hn : D < n) (hn' : n ≤ B) :
      n.gcd P = 1 ↔ Nat.Prime n := by
    rw [hp, primorial_eq]
    constructor
    · intro h
      by_contra hnp
      have hm := Nat.minFac_prime (show n ≠ 1 by omega)
      have hle := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        ((Nat.minFac_sq_le_self (by omega) hnp).trans (hn'.trans hh))
      exact hm.not_dvd_one (h ▸ Nat.dvd_gcd (Nat.minFac_dvd n)
        ((dvd_primeProduct_iff hm).mpr ⟨hm.pos,hle⟩))
    · intro hnp
      exact (hnp.coprime_iff_not_dvd.mpr
        (by simp [dvd_primeProduct_iff hnp, hn.not_ge])).gcd_eq_one
  have ht : productTree (sieveTail P B) D k = primeProduct D B := by
    have he : primeRange D B = (Finset.Ioc D (D+2^k)).filter (fun n =>
        (Nat.ble n B && Nat.beq (n.gcd P) 1) = true) := by
      ext n
      simp only [primeRange, Finset.mem_filter, Finset.mem_Ioc, Bool.and_eq_true_iff,
        Nat.ble_eq, Nat.beq_eq]
      exact ⟨fun h => ⟨⟨h.1.1,h.1.2.trans hk⟩,h.1.2,(mem n h.1.1 h.1.2).mpr h.2⟩,
        fun h => ⟨⟨h.1.1,h.2.1⟩,(mem n h.1.1 h.2.1).mp h.2.2⟩⟩
    rw [productTree_eq, primeProduct, he, Finset.prod_filter]
    rfl
  have hu : primeRange 0 B = primeRange 0 D ∪ primeRange D B := by
    unfold primeRange
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hl]
  rw [ht, hp, primorial_eq, primorial_eq, primeProduct,
    primeProduct, primeProduct, hu, Finset.prod_union]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.Ioc_disjoint_Ioc_of_le le_rfl)

theorem primes27_eq : sieve primes2000 2000 251189 18 = primorial 251189 :=
  sieve_eq (B := 251189) (D := 2000) (P := primes2000) (k := 18)
    primorial_2000.symm (by decide) (by decide) (by decide) (by decide)

end Erdos366
