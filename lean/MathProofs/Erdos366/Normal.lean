import MathProofs.Erdos366.Full
import Mathlib.Data.Nat.Squarefree

/-!
# Normal forms for squarefull and cubefull integers

For each prime, separate its exponent according to its residue modulo two
or three. For a cubefull number the residues one and two specify disjoint
squarefree factors carrying exponents four and five respectively.
-/

namespace Erdos366

/-- A prime exponent is either zero or at least the threshold. -/
theorem full_iff_factorization {k m : ℕ} (hm : 0 < m) :
    Full k m ↔ ∀ p, m.factorization p = 0 ∨ k ≤ m.factorization p := by
  constructor
  · intro h p
    by_cases hp : p.Prime
    · by_cases hd : p ∣ m
      · exact Or.inr ((hp.pow_dvd_iff_le_factorization hm.ne').mp (h p hp hd))
      · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)
    · exact Or.inl (Nat.factorization_eq_zero_of_not_prime m hp)
  · intro h p hp hd
    apply (hp.pow_dvd_iff_le_factorization hm.ne').mpr
    exact (h p).resolve_left (hp.factorization_pos_of_dvd hm.ne' hd).ne'

/-- Apply a zero-preserving function to the exponents in a factorization. -/
private theorem transform (m : ℕ) (f : ℕ → ℕ) (hf : f 0 = 0) :
    ∃ a : ℕ, 0 < a ∧ ∀ p, a.factorization p = f (m.factorization p) := by
  let u := Finsupp.mapRange f hf m.factorization
  have hu : ∀ p ∈ u.support, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primeFactors (n := m) (Finsupp.support_mapRange hp)
  refine ⟨u.prod (· ^ ·), Nat.pos_of_ne_zero ?_, fun p => ?_⟩
  · exact Finsupp.prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (hu _ hp).ne_zero
  · rw [Nat.factorization_prod_pow_eq_self hu]
    exact Finsupp.mapRange_apply

private theorem factorization_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (a ^ 2 * b ^ 3).factorization p = 2 * a.factorization p + 3 * b.factorization p := by
  rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

private theorem factorization_three {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (p : ℕ) :
    (a ^ 3 * b ^ 4 * c ^ 5).factorization p =
      3 * a.factorization p + 4 * b.factorization p + 5 * c.factorization p := by
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

/-- The squarefull normal form. -/
theorem full_two_iff {m : ℕ} (hm : 0 < m) :
    Full 2 m ↔ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ m = a ^ 2 * b ^ 3 := by
  rw [full_iff_factorization hm]
  constructor
  · intro h
    obtain ⟨a, ha, ea⟩ := transform m (fun e => e / 2 - e % 2) rfl
    obtain ⟨b, hb, eb⟩ := transform m (fun e => e % 2) rfl
    refine ⟨a, b, ha, hb, Nat.squarefree_of_factorization_le_one hb.ne' ?_, ?_⟩
    · intro p
      rw [eb]
      omega
    · apply Nat.eq_of_factorization_eq hm.ne' (by positivity)
      intro p
      rw [factorization_two ha hb, ea, eb]
      have := h p
      omega
  · rintro ⟨a, b, ha, hb, _, rfl⟩ p
    rw [factorization_two ha hb]
    omega

/-- The cubefull normal form. -/
theorem full_three_iff {m : ℕ} (hm : 0 < m) :
    Full 3 m ↔ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Squarefree b ∧ Squarefree c ∧
      Nat.Coprime b c ∧ m = a ^ 3 * b ^ 4 * c ^ 5 := by
  rw [full_iff_factorization hm]
  constructor
  · intro h
    obtain ⟨a, ha, ea⟩ := transform m (fun e => if e % 3 = 0 then e / 3 else e / 3 - 1) rfl
    obtain ⟨b, hb, eb⟩ := transform m (fun e => if e % 3 = 1 then 1 else 0) rfl
    obtain ⟨c, hc, ec⟩ := transform m (fun e => if e % 3 = 2 then 1 else 0) rfl
    have hs : Squarefree (b * c) := by
      apply Nat.squarefree_of_factorization_le_one (by positivity)
      intro p
      rw [Nat.factorization_mul hb.ne' hc.ne', Finsupp.add_apply, eb, ec]
      split_ifs <;> omega
    obtain ⟨hbc, sb, sc⟩ := Nat.squarefree_mul_iff.mp hs
    refine ⟨a, b, c, ha, hb, hc, sb, sc, hbc, ?_⟩
    apply Nat.eq_of_factorization_eq hm.ne' (by positivity)
    intro p
    rw [factorization_three ha hb hc, ea, eb, ec]
    have := h p
    split_ifs <;> omega
  · rintro ⟨a, b, c, ha, hb, hc, _, _, _, rfl⟩ p
    rw [factorization_three ha hb hc]
    rcases Nat.eq_zero_or_pos (c.factorization p) with h | h
    · rcases Nat.eq_zero_or_pos (b.factorization p) with h' | h' <;> omega
    · omega

/-- The squarefull decomposition is unique for positive leading factors. -/
theorem normal_two_unique {a b a' b' : ℕ} (ha : 0 < a) (sb : Squarefree b)
    (ha' : 0 < a') (sb' : Squarefree b')
    (he : a ^ 2 * b ^ 3 = a' ^ 2 * b' ^ 3) : a = a' ∧ b = b' := by
  have hv (p : ℕ) : a.factorization p = a'.factorization p ∧
      b.factorization p = b'.factorization p := by
    have e := congrArg (fun m : ℕ => m.factorization p) he
    rw [factorization_two ha (Nat.pos_of_ne_zero sb.ne_zero),
      factorization_two ha' (Nat.pos_of_ne_zero sb'.ne_zero)] at e
    have h := sb.natFactorization_le_one p
    have h' := sb'.natFactorization_le_one p
    omega
  exact ⟨Nat.eq_of_factorization_eq ha.ne' ha'.ne' fun p => (hv p).1,
    Nat.eq_of_factorization_eq sb.ne_zero sb'.ne_zero fun p => (hv p).2⟩

private theorem residue_bound {b c : ℕ} (sb : Squarefree b) (sc : Squarefree c)
    (hbc : Nat.Coprime b c) (p : ℕ) : b.factorization p + c.factorization p ≤ 1 := by
  have h := ((Nat.squarefree_mul hbc).mpr ⟨sb, sc⟩).natFactorization_le_one p
  rwa [Nat.factorization_mul sb.ne_zero sc.ne_zero, Finsupp.add_apply] at h

/-- The cubefull decomposition is unique for positive leading factors. -/
theorem normal_three_unique {a b c a' b' c' : ℕ}
    (ha : 0 < a) (sb : Squarefree b) (sc : Squarefree c) (hbc : Nat.Coprime b c)
    (ha' : 0 < a') (sb' : Squarefree b') (sc' : Squarefree c') (hbc' : Nat.Coprime b' c')
    (he : a ^ 3 * b ^ 4 * c ^ 5 = a' ^ 3 * b' ^ 4 * c' ^ 5) :
    a = a' ∧ b = b' ∧ c = c' := by
  have hv (p : ℕ) : a.factorization p = a'.factorization p ∧
      b.factorization p = b'.factorization p ∧ c.factorization p = c'.factorization p := by
    have e := congrArg (fun m : ℕ => m.factorization p) he
    rw [factorization_three ha (Nat.pos_of_ne_zero sb.ne_zero) (Nat.pos_of_ne_zero sc.ne_zero),
      factorization_three ha' (Nat.pos_of_ne_zero sb'.ne_zero) (Nat.pos_of_ne_zero sc'.ne_zero)] at e
    have h := residue_bound sb sc hbc p
    have h' := residue_bound sb' sc' hbc' p
    omega
  exact ⟨Nat.eq_of_factorization_eq ha.ne' ha'.ne' fun p => (hv p).1,
    Nat.eq_of_factorization_eq sb.ne_zero sb'.ne_zero fun p => (hv p).2.1,
    Nat.eq_of_factorization_eq sc.ne_zero sc'.ne_zero fun p => (hv p).2.2⟩

end Erdos366
