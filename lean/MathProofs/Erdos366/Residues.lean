import MathProofs.Erdos366.Full

/-!
# Two congruence exclusions for cube neighbors

The coprimality of the exponents is an explicit hypothesis. The argument
below handles both orientations and does not require primality of the bases.
-/

namespace Erdos366

private theorem reduce_phi (y m : ℕ) :
    (y % m) ^ 2 + y % m + 1 ≡ y ^ 2 + y + 1 [MOD m] :=
  (((Nat.mod_modEq y m).pow 2).add (Nat.mod_modEq y m)).add_right 1

/-- For the predecessor take `L = y - 1`, and for the successor take
`L = y + 2`. In the ramified case the quadratic contains exactly one
factor of three and the linear factor supplies the other two. -/
theorem ramified_neighbor_mod_nine {L y : ℕ} (hl : L = y - 1 ∨ L = y + 2)
    (hd : 3 ∣ y ^ 2 + y + 1) (hf : Full 3 (L * (y ^ 2 + y + 1))) :
    9 ∣ L ∧ (y ^ 2 + y + 1) / 3 % 9 = 1 := by
  have hy : y % 3 = 1 := by
    have hz : ((y % 3) ^ 2 + y % 3 + 1) % 3 = 0 :=
      (show _ % 3 = _ from reduce_phi y 3).trans (Nat.mod_eq_zero_of_dvd hd)
    rcases (by omega : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2) with h | h | h
    · rw [h] at hz
      contradiction
    · exact h
    · rw [h] at hz
      contradiction
  obtain ⟨t, ht⟩ : ∃ t, y = 3 * t + 1 := ⟨y / 3, by omega⟩
  have he : y ^ 2 + y + 1 = 3 * (3 * (t * (t + 1)) + 1) := by rw [ht]; ring
  have h27 := hf 3 Nat.prime_three (dvd_mul_of_dvd_right hd _)
  rw [he, mul_left_comm L] at h27
  have h9 : 9 ∣ L * (3 * (t * (t + 1)) + 1) :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h27
  have hc := Nat.prime_three.coprime_iff_not_dvd.mpr
    (by omega : ¬ 3 ∣ 3 * (t * (t + 1)) + 1)
  have hL : 9 ∣ L := (hc.pow_left 2).dvd_of_dvd_mul_right h9
  have hprod : 3 ∣ t * (t + 1) := by
    apply Nat.prime_three.dvd_mul.mpr
    omega
  refine ⟨hL, ?_⟩
  rw [he, Nat.mul_div_cancel_left _ Nat.prime_three.pos]
  omega

private theorem pow_period {m p u k : ℕ} (hp : p ≡ u [MOD m])
    (hk : u ^ k ≡ 1 [MOD m]) (a : ℕ) : p ^ a ≡ u ^ (a % k) [MOD m] := by
  refine (hp.pow a).trans ?_
  have h := hk.pow (a / k)
  rw [one_pow] at h
  have h' := h.mul_left (u ^ (a % k))
  rwa [← pow_mul, ← pow_add, Nat.mod_add_div, mul_one] at h'

private theorem phi_period {m k y a b p q u v : ℕ} (he : y ^ 2 + y + 1 = 3 * p ^ a * q ^ b)
    (hp : p ≡ u [MOD m]) (hq : q ≡ v [MOD m])
    (hu : u ^ k ≡ 1 [MOD m]) (hv : v ^ k ≡ 1 [MOD m]) :
    (y % m) ^ 2 + y % m + 1 ≡ 3 * u ^ (a % k) * v ^ (b % k) [MOD m] := by
  have h := reduce_phi y m
  rw [he] at h
  exact h.trans (((pow_period hp hu a).mul_left 3).mul (pow_period hq hv b))

private theorem prod_period {a b p q u v : ℕ} (h9 : p ^ a * q ^ b % 9 = 1)
    (hp : p ≡ u [MOD 9]) (hq : q ≡ v [MOD 9])
    (hu : u ^ 3 ≡ 1 [MOD 9]) (hv : v ^ 3 ≡ 1 [MOD 9]) :
    u ^ (a % 3) * v ^ (b % 3) % 9 = 1 :=
  (show _ % 9 = _ from ((pow_period hp hu a).mul (pow_period hq hv b)).symm).trans h9

private theorem table11 : ∀ i j : Fin 2, ∀ t : Fin 11,
    t.val ^ 2 + t.val + 1 ≡ 3 * 10 ^ i.val * 1 ^ j.val [MOD 11] → i.val = 0 := by
  decide +kernel

private theorem table13 : ∀ i j : Fin 12, i.val % 2 = 0 → i.val % 3 = j.val % 3 →
    ∀ t : Fin 13, t.val ^ 2 + t.val + 1 ≡ 3 * 4 ^ i.val * 2 ^ j.val [MOD 13] →
      j.val % 2 = 0 := by
  decide +kernel

private theorem table7 : ∀ i j : Fin 6, i.val % 3 = 0 →
    ∀ t : Fin 7, t.val ^ 2 + t.val + 1 ≡ 3 * 6 ^ i.val * 3 ^ j.val [MOD 7] →
      j.val % 3 ≠ 1 := by
  decide +kernel

private theorem table61 : ∀ i j : Fin 15, i.val % 3 = 0 →
    ∀ t : Fin 61, t.val ^ 2 + t.val + 1 ≡ 3 * 13 ^ i.val * 12 ^ j.val [MOD 61] →
      j.val % 3 ≠ 2 := by
  decide +kernel

private theorem table9a : ∀ i j : Fin 3, 7 ^ i.val * 4 ^ j.val % 9 = 1 → i.val = j.val := by
  decide +kernel

private theorem table9b : ∀ i j : Fin 3, 4 ^ i.val * 1 ^ j.val % 9 = 1 → i.val = 0 := by
  decide +kernel

private def remFin (m x : ℕ) [NeZero m] : Fin m := ⟨x % m, Nat.mod_lt x (NeZero.pos m)⟩

private theorem reduce_base {n m p u v : ℕ} (hp : p % n = u)
    (hd : m ∣ n) (hu : u % m = v) : p ≡ v [MOD m] := by
  have h : p % m = v := by rw [← Nat.mod_mod_of_dvd p hd, hp, hu]
  exact h ▸ (Nat.mod_modEq p m).symm

private theorem exclude1287 {a b p q y : ℕ} (hab : Nat.Coprime a b)
    (he : y ^ 2 + y + 1 = 3 * p ^ a * q ^ b) (h9 : p ^ a * q ^ b % 9 = 1)
    (hp : p % 1287 = 43) (hq : q % 1287 = 67) : False := by
  have h3 : a % 3 = b % 3 := table9a (remFin 3 a) (remFin 3 b)
    (prod_period (u := 7) (v := 4) h9 (reduce_base hp (by decide) rfl)
      (reduce_base hq (by decide) rfl) rfl rfl)
  have ha : a % 2 = 0 := table11 (remFin 2 a) (remFin 2 b) (remFin 11 y)
    (phi_period (k := 2) (u := 10) (v := 1) he (reduce_base hp (by decide) rfl)
      (reduce_base hq (by decide) rfl) rfl rfl)
  have hb : b % 12 % 2 = 0 := table13 (remFin 12 a) (remFin 12 b)
    (by change a % 12 % 2 = 0; omega) (by change a % 12 % 3 = b % 12 % 3; omega)
    (remFin 13 y) (phi_period (k := 12) (u := 4) (v := 2) he
      (reduce_base hp (by decide) rfl) (reduce_base hq (by decide) rfl) rfl rfl)
  have hg : 2 ∣ a.gcd b := Nat.dvd_gcd (by omega) (by omega)
  rw [hab.gcd_eq_one] at hg
  exact Nat.prime_two.not_dvd_one hg

private theorem exclude3843 {a b p q y : ℕ} (hab : Nat.Coprime a b)
    (he : y ^ 2 + y + 1 = 3 * p ^ a * q ^ b) (h9 : p ^ a * q ^ b % 9 = 1)
    (hp : p % 3843 = 13) (hq : q % 3843 = 73) : False := by
  have ha : a % 3 = 0 := table9b (remFin 3 a) (remFin 3 b)
    (prod_period (u := 4) (v := 1) h9 (reduce_base hp (by decide) rfl)
      (reduce_base hq (by decide) rfl) rfl rfl)
  have h7 : b % 6 % 3 ≠ 1 := table7 (remFin 6 a) (remFin 6 b)
    (by change a % 6 % 3 = 0; omega) (remFin 7 y)
    (phi_period (k := 6) (u := 6) (v := 3) he (reduce_base hp (by decide) rfl)
      (reduce_base hq (by decide) rfl) rfl rfl)
  have h61 : b % 15 % 3 ≠ 2 := table61 (remFin 15 a) (remFin 15 b)
    (by change a % 15 % 3 = 0; omega) (remFin 61 y)
    (phi_period (k := 15) (u := 13) (v := 12) he (reduce_base hp (by decide) rfl)
      (reduce_base hq (by decide) rfl) rfl rfl)
  have hg : 3 ∣ a.gcd b := Nat.dvd_gcd (by omega) (by omega)
  rw [hab.gcd_eq_one] at hg
  exact Nat.prime_three.not_dvd_one hg

/-- The two residue pairs are impossible for either orientation, at any height.
Interchanging `(p,a)` with `(q,b)` gives the reversed exclusions. -/
theorem ramified_residue_exclusions {a b p q y L : ℕ} (hab : Nat.Coprime a b)
    (hl : L = y - 1 ∨ L = y + 2) (he : y ^ 2 + y + 1 = 3 * p ^ a * q ^ b)
    (hf : Full 3 (L * (y ^ 2 + y + 1))) :
    ¬ (p % 1287 = 43 ∧ q % 1287 = 67) ∧ ¬ (p % 3843 = 13 ∧ q % 3843 = 73) := by
  have hd : 3 ∣ y ^ 2 + y + 1 := by rw [he, mul_assoc]; exact dvd_mul_right _ _
  have h9 := (ramified_neighbor_mod_nine hl hd hf).2
  rw [he, mul_assoc, Nat.mul_div_cancel_left _ Nat.prime_three.pos] at h9
  exact ⟨fun h => exclude1287 hab he h9 h.1 h.2, fun h => exclude3843 hab he h9 h.1 h.2⟩

/-- The same exclusions directly for a cube predecessor or a cube successor,
with both orderings of the two bases. -/
theorem ramified_cube_neighbors {a b p q y : ℕ} (hab : Nat.Coprime a b)
    (he : y ^ 2 + y + 1 = 3 * p ^ a * q ^ b)
    (hf : Full 3 (y ^ 3 - 1) ∨ Full 3 ((y + 1) ^ 3 + 1)) :
    (¬ (p % 1287 = 43 ∧ q % 1287 = 67) ∧ ¬ (p % 3843 = 13 ∧ q % 3843 = 73)) ∧
    (¬ (q % 1287 = 43 ∧ p % 1287 = 67) ∧ ¬ (q % 3843 = 13 ∧ p % 3843 = 73)) := by
  obtain ⟨L, hl, h⟩ : ∃ L, (L = y - 1 ∨ L = y + 2) ∧ Full 3 (L * (y ^ 2 + y + 1)) := by
    rcases hf with h | h
    · refine ⟨y - 1, .inl rfl, ?_⟩
      cases y with
      | zero => exact h
      | succ t =>
        rw [Nat.succ_sub_one]
        rwa [Nat.sub_eq_of_eq_add (by ring :
          (t + 1) ^ 3 = t * ((t + 1) ^ 2 + (t + 1) + 1) + 1)] at h
    · refine ⟨y + 2, .inr rfl, ?_⟩
      rwa [show (y + 1) ^ 3 + 1 = (y + 2) * (y ^ 2 + y + 1) by ring] at h
  exact ⟨ramified_residue_exclusions hab hl he h,
    ramified_residue_exclusions hab.symm hl (he.trans (mul_right_comm _ _ _)) h⟩

end Erdos366
