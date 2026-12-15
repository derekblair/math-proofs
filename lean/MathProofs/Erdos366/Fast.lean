import MathProofs.Erdos366.Primes

/-!
# A bounded, single-step stripping rule

For the closed numerical check, the exponent bound lets us replace a
variable number of gcd divisions by one more gcd. The argument works
with any fifth-root cutoff, including the smaller regression ranges.
-/

namespace Erdos366

def roughPart (n g : ℕ) : ℕ := n / n.gcd (g ^ 90)

theorem roughPart_spec {n B : ℕ} (hn : 0 < n) (h : n ≤ 10 ^ 27)
    {p : ℕ} (hp : p.Prime) :
    (roughPart n (n.gcd (primorial B))).factorization p =
      if p ≤ B then 0 else n.factorization p := by
  let g := n.gcd (primorial B)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  change (roughPart n g).factorization p = _
  rw [roughPart, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hn.ne' (pow_ne_zero 90 hg.ne'), Nat.factorization_pow,
    Finsupp.tsub_apply, Finsupp.inf_apply, Finsupp.smul_apply, smul_eq_mul]
  have hg' : p ∣ g ↔ p ∣ n ∧ p ≤ B := by
    simp [g, Nat.dvd_gcd_iff, primorial_eq, dvd_primeProduct_iff hp, hp.pos]
  by_cases hd : p ∣ g
  · have hv := hp.factorization_pos_of_dvd hg.ne' hd
    have he : n.factorization p < 90 := by
      by_contra! he
      have hd' := (hp.pow_dvd_iff_le_factorization hn.ne').mpr he
      exact (by decide : 10 ^ 27 < 2 ^ 90).not_ge
        ((Nat.pow_le_pow_left hp.two_le _).trans ((Nat.le_of_dvd hn hd').trans h))
    rw [ite_eq_left (hg'.mp hd).2]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    split
    · next hb =>
      rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hd (hg'.mpr ⟨h,hb⟩))]
      simp
    · simp

def accepts (root : ℕ → Bool) (P n : ℕ) : Bool :=
  let g := n.gcd P
  Nat.beq (n % (g * g)) 0 && root (roughPart n g)

theorem accepts_iff {root : ℕ → Bool}
    (hroot : ∀ q, q ≤ 10 ^ 27 → (root q = true ↔ IsSquare q ∨ ∃ x : ℕ, q = x ^ 3))
    {n B : ℕ} (hn : 0 < n) (h : n ≤ 10 ^ 27) (hb : n ≤ B ^ 5) :
    accepts root (primorial B) n = true ↔ Full 2 n := by
  let g := n.gcd (primorial B)
  let r := roughPart n g
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hn)
  have hl : r ≤ n := Nat.div_le_self _ _
  have hs {p : ℕ} (hp : p.Prime) : r.factorization p =
      if p ≤ B then 0 else n.factorization p := roughPart_spec hn h hp
  have hrough : ∀ p, Nat.Prime p → p ∣ r → B < p := by
    intro p hp hd
    have hv := hp.factorization_pos_of_dvd hr.ne' hd
    rw [hs hp] at hv
    split at hv <;> omega
  have hdet : g = detected 0 B n := by rw [detected, ← Nat.gcd_rec, ← primorial_eq]
  change (Nat.beq (n % (g * g)) 0 && root r) = true ↔ _
  rw [Bool.and_eq_true_iff, Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero, ← pow_two,
    hdet, detected_sq_dvd_iff hn, hroot r (hl.trans h), ← residual_iff hr (hl.trans hb) hrough]
  constructor
  · rintro ⟨hsmall, hbig⟩ p hp hd
    by_cases hpb : p ≤ B
    · exact hsmall p hp hd hp.pos hpb
    have hv := hs hp
    simp only [hpb, ↓reduceIte] at hv
    have hpr := (hp.dvd_iff_one_le_factorization hr.ne').mpr
      (hv.symm ▸ hp.factorization_pos_of_dvd hn.ne' hd)
    rw [hp.pow_dvd_iff_le_factorization hn.ne', ← hv]
    exact (hp.pow_dvd_iff_le_factorization hr.ne').mp (hbig p hp hpr)
  · intro hf
    refine ⟨fun p hp hd _ _ => hf p hp hd, fun p hp hd => ?_⟩
    have hv := hs hp
    simp only [(hrough p hp hd).not_ge, ↓reduceIte] at hv
    have hpn := (hp.dvd_iff_one_le_factorization hn.ne').mpr
      (hv ▸ hp.factorization_pos_of_dvd hr.ne' hd)
    rw [hp.pow_dvd_iff_le_factorization hr.ne', hv]
    exact (hp.pow_dvd_iff_le_factorization hn.ne').mp (hf p hp hpn)

end Erdos366
