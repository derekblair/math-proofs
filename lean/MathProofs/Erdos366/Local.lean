import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Local coefficient tests for the fixed-kernel equation

We consider the equation `A * v ^ 3 = B * u ^ 2 + 1`. The tests at large
coefficient primes use the square and cube criteria in a prime field.
-/

namespace Erdos366

/-- Test for a unit square root of `-B` at an odd prime. -/
def sqTest (B p : ℕ) : Bool := (p - B % p) ^ ((p - 1) / 2) % p == 1

/-- Test for a cube root of a unit `A` at a prime. -/
def cubeTest (A p : ℕ) : Bool := p % 3 != 1 || (A % p) ^ ((p - 1) / 3) % p == 1

/-- The five coefficient tests, independent of a height bound. -/
def Local (A B : ℕ) : Prop :=
  (2 ∣ A → B % 8 = 7) ∧ (3 ∣ A → B % 3 = 2) ∧
  (3 ∣ B → A % 9 = 1 ∨ A % 9 = 8) ∧
  (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ A → sqTest B p = true) ∧
  (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ B → cubeTest A p = true)

/-- Solubility modulo every positive integer. -/
def Everywhere (A B : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ u v : ZMod m, (A : ZMod m) * v ^ 3 = B * u ^ 2 + 1

variable {p A B : ℕ}

private theorem sqTest_iff (B : ℕ) (hp : 5 ≤ p) :
    sqTest B p = true ↔ (-(B : ZMod p)) ^ ((p - 1) / 2) = 1 := by
  have hm : B % p ≤ p := (Nat.mod_lt _ (by omega : 0 < p)).le
  unfold sqTest
  rw [beq_iff_eq, ← Nat.mod_eq_of_lt (show 1 < p by omega),
    ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_sub hm, ZMod.natCast_self,
    ZMod.natCast_mod, Nat.cast_one, zero_sub]

private theorem cubeTest_iff (A : ℕ) (hp : 5 ≤ p) :
    cubeTest A p = true ↔ (p % 3 = 1 → (A : ZMod p) ^ ((p - 1) / 3) = 1) := by
  by_cases h : p % 3 = 1
  · simp only [cubeTest, h, true_implies,
      bne_self_eq_false, Bool.false_or, beq_iff_eq]
    rw [← Nat.mod_eq_of_lt (show 1 < p by omega), ← ZMod.natCast_eq_natCast_iff',
      Nat.cast_pow, ZMod.natCast_mod, Nat.cast_one]
  · simp [cubeTest, h]

private theorem euler_of_inv [Fact p.Prime] {a x : ZMod p} {k : ℕ}
    (hk : 0 < k) (h : a * x ^ k = 1) (hd : k ∣ p - 1) :
    a ^ ((p - 1) / k) = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [zero_pow hk.ne'] at h
  have ht := congrArg (· ^ ((p - 1) / k)) h
  rwa [mul_pow, ← pow_mul, Nat.mul_div_cancel' hd, ZMod.pow_card_sub_one_eq_one hx,
    mul_one, one_pow] at ht

theorem Everywhere.local {A B : ℕ} (h : Everywhere A B)
    (h₂ : 2 ∣ A → 8 ∣ A) (h₃ : 3 ∣ B → 9 ∣ B) : Local A B := by
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_, ?_, ?_⟩
  · obtain ⟨u, v, he⟩ := h 8 (by decide)
    rw [(ZMod.natCast_eq_zero_iff A 8).mpr (h₂ hd), zero_mul] at he
    have aux : ∀ b x : ZMod 8, 0 = b * x ^ 2 + 1 → b.val = 7 := by decide
    exact (ZMod.val_natCast 8 B).symm.trans (aux B u he)
  · obtain ⟨u, v, he⟩ := h 3 (by decide)
    rw [(ZMod.natCast_eq_zero_iff A 3).mpr hd, zero_mul] at he
    have aux : ∀ b x : ZMod 3, 0 = b * x ^ 2 + 1 → b.val = 2 := by decide
    exact (ZMod.val_natCast 3 B).symm.trans (aux B u he)
  · obtain ⟨u, v, he⟩ := h 9 (by decide)
    rw [(ZMod.natCast_eq_zero_iff B 9).mpr (h₃ hd), zero_mul, zero_add] at he
    have aux : ∀ a x : ZMod 9, a * x ^ 3 = 1 → a.val = 1 ∨ a.val = 8 := by decide
    simpa only [ZMod.val_natCast] using aux A v he
  · intro p hp h5 hd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, v, he⟩ := h p hp.pos
    rw [(ZMod.natCast_eq_zero_iff A p).mpr hd, zero_mul] at he
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    apply (sqTest_iff B h5).mpr
    apply euler_of_inv (x := u) (by decide)
    · linear_combination he
    · exact ⟨k, by omega⟩
  · intro p hp h5 hd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, v, he⟩ := h p hp.pos
    rw [(ZMod.natCast_eq_zero_iff B p).mpr hd, zero_mul, zero_add] at he
    apply (cubeTest_iff A h5).mpr
    intro hc
    exact euler_of_inv (by decide) he (by omega)

theorem Everywhere.local_canonical {b c d : ℕ} (h : Everywhere (b ^ 4 * c ^ 5) (d ^ 3)) :
    Local (b ^ 4 * c ^ 5) (d ^ 3) := by
  apply h.local
  · intro h
    rcases Nat.prime_two.dvd_mul.mp h with hb | hc
    · exact dvd_mul_of_dvd_left
        (dvd_trans (pow_dvd_pow 2 (show 3 ≤ 4 by decide))
          (pow_dvd_pow_of_dvd (Nat.prime_two.dvd_of_dvd_pow hb) 4)) _
    · exact dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow 2 (show 3 ≤ 5 by decide))
          (pow_dvd_pow_of_dvd (Nat.prime_two.dvd_of_dvd_pow hc) 5)) _
  · intro h
    exact dvd_trans (pow_dvd_pow 3 (show 2 ≤ 3 by decide))
      (pow_dvd_pow_of_dvd (Nat.prime_three.dvd_of_dvd_pow h) 3)

theorem local_of_eq {b c d u v : ℕ} (he : b ^ 4 * c ^ 5 * v ^ 3 = d ^ 3 * u ^ 2 + 1) :
    Local (b ^ 4 * c ^ 5) (d ^ 3) := by
  apply Everywhere.local_canonical
  intro m _
  refine ⟨u, v, ?_⟩
  exact_mod_cast congrArg (Nat.cast : ℕ → ZMod m) he

section PrimeField

variable [Fact p.Prime]

private theorem exists_inv_pow {a : ZMod p} {k j : ℕ} (ha : a ≠ 0)
    (hj : 0 < j) (hk : k * j = p - 1) (h : a ^ j = 1) : ∃ t, a * t ^ k = 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨n, hn⟩ : Units.mk0 a ha ∈ Submonoid.powers g := by
    rw [mem_powers_iff_mem_zpowers]
    apply hg
  have hn' : (g : ZMod p) ^ n = a := by
    simpa using congrArg Units.val hn
  have hd : k * j ∣ n * j := by
    rw [hk, ← ZMod.card_units, ← Nat.card_eq_fintype_card,
      ← orderOf_eq_card_of_forall_mem_zpowers hg]
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    simpa [pow_mul, hn'] using h
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right hj hd
  refine ⟨((g : ZMod p) ^ m)⁻¹, ?_⟩
  rw [inv_pow, ← pow_mul, mul_comm m, hn', mul_inv_cancel₀ ha]

private theorem first_cube_residue (hp : 5 ≤ p) (hne : p % 3 ≠ 1)
    {a : ZMod p} (ha : a ≠ 0) : ∃ t, a * t ^ 3 = 1 := by
  have hq := Fact.out (p := p.Prime)
  have hnd : ¬3 ∣ p := by rw [hq.dvd_iff_eq (by decide)]; omega
  refine ⟨a ^ ((p - 2) / 3), ?_⟩
  rw [← pow_mul, ← pow_succ', show (p - 2) / 3 * 3 + 1 = p - 1 by omega,
    ZMod.pow_card_sub_one_eq_one ha]

/-- The sole positive exponent `3 * i` in this binomial expansion divisible
by the order of the multiplicative group is `p - 1`. -/
private theorem cubic_sum {a b : ZMod p} {i n : ℕ} :
    (∑ x : (ZMod p)ˣ, (a * (x : ZMod p) ^ 3) ^ i * b ^ (n - i) * n.choose i) =
    a ^ i * (if p - 1 ∣ 3 * i then -1 else 0) * b ^ (n - i) * n.choose i := by
  simp_rw [mul_pow, ← pow_mul]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    FiniteField.sum_pow_units, ZMod.card]

/-- Elementary replacement for a point-count estimate. If every value
were a nonsquare, its `p / 2` power would be constant. Summing the binomial
expansion over the units leaves a single nonzero term after cancellation. -/
private theorem square_on_cubic (hp : 5 ≤ p) (hc : p % 3 = 1)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x : ZMod p, IsSquare (a * x ^ 3 + b) := by
  have hq := Fact.out (p := p.Prime)
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
  by_contra! hn
  have hs (x : ZMod p) : (a * x ^ 3 + b) ^ (p / 2) = -1 := by
    have hz : a * x ^ 3 + b ≠ 0 := fun h => hn x (h ▸ IsSquare.zero)
    have hs' : ((a * x ^ 3 + b) ^ (p / 2)) ^ 2 = 1 := by
      rw [← pow_mul, show p / 2 * 2 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hz]
    apply (sq_eq_one_iff.mp hs').resolve_left
    intro he
    apply hn x
    apply (FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; omega) hz).mpr
    rwa [ZMod.card]
  have ht : (∑ x : (ZMod p)ˣ, (a * (x : ZMod p) ^ 3 + b) ^ (p / 2)) =
      ∑ _x : (ZMod p)ˣ, b ^ (p / 2) := by
    have hz : b ^ (p / 2) = -1 := by simpa using hs 0
    simp only [hs, hz]
  simp_rw [add_pow, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one] at ht
  rw [Finset.sum_add_distrib, add_eq_right, Finset.sum_comm] at ht
  let m := p / 3 - 1
  have hm : 3 * (m + 1) = p - 1 := by unfold m; omega
  have hmt : m ∈ Finset.range (p / 2) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem m hmt] at ht
  · rw [cubic_sum, hm, ite_eq_left (dvd_refl _)] at ht
    have hbin : (((p / 2).choose (m + 1) : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, ← hq.coprime_iff_not_dvd]
      exact hq.coprime_choose_of_lt (by omega) (by omega)
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ hb)) hbin) ht
  · intro i hi hi'
    have hi'' := Finset.mem_range.mp hi
    have hd : ¬p - 1 ∣ 3 * (i + 1) := by
      intro hd
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
      omega
    rw [cubic_sum, ite_eq_right hd, mul_zero, zero_mul, zero_mul]

/-- For large primes, the two residue tests suffice even at primes not
dividing either coefficient. -/
theorem Local.large_prime (h : Local A B) (hp : 5 ≤ p) :
    ∃ u v : ZMod p, (A : ZMod p) * v ^ 3 = B * u ^ 2 + 1 := by
  have hq := Fact.out (p := p.Prime)
  by_cases ha : (A : ZMod p) = 0
  · have hs := (sqTest_iff B hp).mp (h.2.2.2.1 p hq hp ((ZMod.natCast_eq_zero_iff _ _).mp ha))
    have hne : -(B : ZMod p) ≠ 0 := by
      intro e
      rw [e, zero_pow (by omega : (p - 1) / 2 ≠ 0)] at hs
      exact zero_ne_one hs
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
    obtain ⟨u, hu⟩ := exists_inv_pow (k := 2) hne (by omega) (by omega) hs
    refine ⟨u, 0, ?_⟩
    rw [ha]
    linear_combination hu
  by_cases hc : p % 3 = 1
  · by_cases hb : (B : ZMod p) = 0
    · have hs := (cubeTest_iff A hp).mp
        (h.2.2.2.2 p hq hp ((ZMod.natCast_eq_zero_iff _ _).mp hb)) hc
      obtain ⟨v, hv⟩ := exists_inv_pow (k := 3) ha (by omega) (by omega) hs
      exact ⟨0, v, by simpa using hv⟩
    obtain ⟨v, u, e⟩ := square_on_cubic hp hc (div_ne_zero ha hb)
      (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hb)
    refine ⟨u, v, ?_⟩
    field_simp at e
    linear_combination e
  · obtain ⟨v, hv⟩ := first_cube_residue hp hc ha
    exact ⟨0, v, by simpa using hv⟩

end PrimeField

section Lifting

/-- In a regular lift we take `P = c = p`. For the exceptional lifts
`(P,c) = (8,4)` or `(9,3)`, the derivative contributes one extra factor
of `p`. In all cases the first-order term covers all next digits. -/
private theorem lift_int [Fact p.Prime] (F D : ℤ → ℤ) (P c x₀ : ℤ)
    (hc : (p : ℤ) ∣ c) (h₀ : P ∣ F x₀)
    (hu : ∀ x : ℤ, (x : ZMod p) = x₀ → (D x : ZMod p) ≠ 0)
    (he : ∀ x t q : ℤ, (p : ℤ) * P * q ∣ F (x + c * q * t) - (F x + P * q * (D x * t)))
    (k : ℕ) : ∃ x : ℤ, (p : ℤ) ^ k ∣ F x := by
  suffices ∃ x : ℤ, (x : ZMod p) = x₀ ∧ P * (p : ℤ) ^ k ∣ F x by
    obtain ⟨x, _, hx⟩ := this
    exact ⟨x, (dvd_mul_left _ _).trans hx⟩
  induction k with
  | zero => exact ⟨x₀, rfl, by simpa using h₀⟩
  | succ k ih =>
    obtain ⟨x, hx, z, hz⟩ := ih
    let t : ℤ := (-(z : ZMod p) / D x).val
    have ht : (t : ZMod p) = -(z : ZMod p) / D x := by
      unfold t
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hd : (p : ℤ) ∣ z + D x * t := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, ht,
        mul_div_cancel₀ _ (hu x hx), add_neg_cancel]
    obtain ⟨u, hu⟩ := hd
    obtain ⟨v, hv⟩ := he x t (p ^ k)
    refine ⟨x + c * p ^ k * t, ?_, u + v, ?_⟩
    · rw [Int.cast_add, Int.cast_mul, Int.cast_mul,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc, zero_mul, zero_mul, add_zero, hx]
    · rw [pow_succ]
      linear_combination hv + hz + P * (p : ℤ) ^ k * hu

/-- A unit partial derivative in the square variable suffices. -/
private theorem lift_square [Fact p.Prime] (u v : ZMod p)
    (he : (A : ZMod p) * v ^ 3 = B * u ^ 2 + 1) (hu : 2 * (B : ZMod p) * u ≠ 0)
    (k : ℕ) : ∃ u v : ZMod (p ^ k), (A : ZMod (p ^ k)) * v ^ 3 = B * u ^ 2 + 1 := by
  obtain ⟨x, hx⟩ := lift_int (p := p) (fun x => B * x ^ 2 + 1 - A * (v.val : ℤ) ^ 3)
    (fun x => 2 * B * x) p p u.val (dvd_refl _) (by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
        Int.cast_one, ZMod.natCast_zmod_val, he, sub_self]) (by
      intro x hx
      simpa [hx] using hu) (by
      intro x t q
      exact ⟨B * q * t ^ 2, by ring⟩) k
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  refine ⟨x, v.val, ?_⟩
  symm
  simpa [sub_eq_zero] using hx

/-- A unit partial derivative in the cube variable suffices. -/
private theorem lift_cube [Fact p.Prime] (u v : ZMod p)
    (he : (A : ZMod p) * v ^ 3 = B * u ^ 2 + 1) (hv : 3 * (A : ZMod p) * v ^ 2 ≠ 0)
    (k : ℕ) : ∃ u v : ZMod (p ^ k), (A : ZMod (p ^ k)) * v ^ 3 = B * u ^ 2 + 1 := by
  obtain ⟨x, hx⟩ := lift_int (p := p) (fun x => A * x ^ 3 - (B * (u.val : ℤ) ^ 2 + 1))
    (fun x => 3 * A * x ^ 2) p p v.val (dvd_refl _) (by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
        Int.cast_one, ZMod.natCast_zmod_val, he, sub_self]) (by
      intro x hx
      simpa [hx] using hv) (by
      intro x t q
      exact ⟨A * q * t ^ 2 * (3 * x + p * q * t), by ring⟩) k
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  refine ⟨u.val, x, ?_⟩
  simpa [sub_eq_zero] using hx

private theorem lift_two (hb : B % 8 = 7) (k : ℕ) :
    ∃ u v : ZMod (2 ^ k), (A : ZMod (2 ^ k)) * v ^ 3 = B * u ^ 2 + 1 := by
  obtain ⟨x, hx⟩ := lift_int (p := 2) (fun x => B * x ^ 2 + 1)
    (fun x => B * x) 8 4 1 (by decide) (by norm_num; omega) (by
      intro x hx
      rw [Int.cast_mul, Int.cast_natCast, hx, ← ZMod.natCast_mod B 2, show B % 2 = 1 by omega]
      decide) (by
      intro x t q
      exact ⟨B * q * t ^ 2, by norm_num; ring⟩) k
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  refine ⟨x, 0, ?_⟩
  simpa using hx.symm

private theorem lift_three (ha : A % 9 = 1 ∨ A % 9 = 8) (k : ℕ) :
    ∃ u v : ZMod (3 ^ k), (A : ZMod (3 ^ k)) * v ^ 3 = B * u ^ 2 + 1 := by
  obtain ⟨x₀, h₀, hunit⟩ : ∃ x₀ : ℤ, 9 ∣ (A : ℤ) * x₀ ^ 3 - 1 ∧
      (A : ZMod 3) * (x₀ : ZMod 3) ^ 2 ≠ 0 := by
    rcases ha with h | h
    · refine ⟨1, by norm_num; omega, ?_⟩
      rw [← ZMod.natCast_mod A 3, show A % 3 = 1 by omega]
      decide
    · refine ⟨-1, by norm_num; omega, ?_⟩
      rw [← ZMod.natCast_mod A 3, show A % 3 = 2 by omega]
      decide
  obtain ⟨x, hx⟩ := lift_int (p := 3) (fun x => A * x ^ 3 - 1)
    (fun x => A * x ^ 2) 9 3 x₀ (by decide) h₀ (by
      intro x hx
      simpa [hx] using hunit) (by
      intro x t q
      exact ⟨A * q * t ^ 2 * (x + q * t), by norm_num; ring⟩) k
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  refine ⟨0, x, ?_⟩
  simpa [sub_eq_zero] using hx

end Lifting

theorem Local.prime_power (h : Local A B) (hp : p.Prime) (k : ℕ) :
    ∃ u v : ZMod (p ^ k), (A : ZMod (p ^ k)) * v ^ 3 = B * u ^ 2 + 1 := by
  by_cases h2 : p = 2
  · subst p
    by_cases ha : 2 ∣ A
    · exact lift_two (h.1 ha) k
    have hu : (A : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr (by
      exact ⟨A / 2, by omega⟩)
    apply lift_cube (p := 2) 0 1 _ _ k
    · simp [hu]
    · rw [hu]
      decide
  by_cases h3 : p = 3
  · subst p
    by_cases hb : 3 ∣ B
    · exact lift_three (h.2.2.1 hb) k
    have hbn : (B : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hb
    have hu : 2 * (B : ZMod 3) * 1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by decide) hbn) one_ne_zero
    by_cases ha : (A : ZMod 3) = 0
    · have hba := h.2.1 ((ZMod.natCast_eq_zero_iff _ _).mp ha)
      apply lift_square (p := 3) 1 0 _ hu k
      rw [ha, ← ZMod.natCast_mod B 3, hba]
      decide
    apply lift_square (p := 3) 1 ((B + 1) / A) _ hu k
    rw [ZMod.pow_card, mul_div_cancel₀ _ ha, one_pow, mul_one]
  have : Fact p.Prime := ⟨hp⟩
  have h5 : 5 ≤ p := by
    have := hp.two_le
    have : p ≠ 4 := fun hf => (by decide : ¬Nat.Prime 4) (hf ▸ hp)
    omega
  obtain ⟨u, v, he⟩ := h.large_prime h5
  by_cases hu : 2 * (B : ZMod p) * u = 0
  · have hn₂ : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hn₃ : (3 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hz : (B : ZMod p) * u ^ 2 = 0 := by
      rw [mul_assoc, mul_eq_zero] at hu
      rw [sq, ← mul_assoc, hu.resolve_left hn₂, zero_mul]
    rw [hz, zero_add] at he
    have he' : (A : ZMod p) * v ^ 3 ≠ 0 := he ▸ one_ne_zero
    apply lift_cube u v _ _ k
    · rw [he, hz, zero_add]
    · simp only [ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff (by decide : 3 ≠ 0)] at he'
      exact mul_ne_zero (mul_ne_zero hn₃ he'.1) (pow_ne_zero _ he'.2)
  · exact lift_square u v he hu k

/-- Combine the prime-power solutions by the Chinese remainder theorem. -/
theorem Local.everywhere (h : Local A B) : Everywhere A B := by
  intro m
  induction m using Nat.recOnPrimeCoprime with
  | zero => intro hm; omega
  | prime_pow p k hp => exact fun _ => h.prime_power hp k
  | coprime m n hm hn hc im in' =>
    intro _
    obtain ⟨u, v, e⟩ := im (by omega)
    obtain ⟨x, y, f⟩ := in' (by omega)
    let φ := ZMod.chineseRemainder hc
    refine ⟨φ.symm (u, x), φ.symm (v, y), φ.injective ?_⟩
    rw [map_mul, map_natCast, map_pow, φ.apply_symm_apply, map_add, map_mul, map_natCast,
      map_pow, φ.apply_symm_apply, map_one]
    exact Prod.ext e f

/-- Exact local criterion for the canonical coefficients. No coprimality
or squarefreeness assumptions are needed for this equivalence. -/
theorem local_iff_everywhere (b c d : ℕ) :
    Local (b ^ 4 * c ^ 5) (d ^ 3) ↔ Everywhere (b ^ 4 * c ^ 5) (d ^ 3) :=
  ⟨Local.everywhere, Everywhere.local_canonical⟩

end Erdos366
