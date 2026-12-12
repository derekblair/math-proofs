import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree

namespace CubefullNormalForm

/-- The positivity constraint excludes zero, whose Mathlib factorization is zero. -/
def ThreeFull (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p, n.factorization p = 0 ∨ 3 ≤ n.factorization p

/-- Every permitted exponent has exactly one of the forms 3x, 3x+4, 3x+5. -/
def expB (e : ℕ) : ℕ := if e % 3 = 1 then 1 else 0
def expC (e : ℕ) : ℕ := if e % 3 = 2 then 1 else 0
def expA (e : ℕ) : ℕ := (e - 4 * expB e - 5 * expC e) / 3

theorem expSplit {e : ℕ} (he : e = 0 ∨ 3 ≤ e) :
    e = 3 * expA e + 4 * expB e + 5 * expC e := by
  unfold expA expB expC
  split <;> rename_i h₁ <;> split <;> rename_i h₂ <;> omega

theorem expUnique {e x y z : ℕ} (he : e = 3*x + 4*y + 5*z)
    (hy : y ≤ 1) (hz : z ≤ 1) (hbc : y = 0 ∨ z = 0) :
    x = expA e ∧ y = expB e ∧ z = expC e := by
  unfold expA expB expC
  split <;> rename_i h₁ <;> split <;> rename_i h₂ <;> omega

private theorem realize (n : ℕ) (f : ℕ → ℕ) (h0 : f 0 = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ p, m.factorization p = f (n.factorization p) := by
  let g := Finsupp.mapRange f h0 n.factorization
  have hg : ∀ p ∈ g.support, Nat.Prime p := by
    intro p hp
    by_contra h
    apply (Finsupp.mem_support_iff.mp hp)
    change Finsupp.mapRange f h0 n.factorization p = 0
    rw [Finsupp.mapRange_apply, Nat.factorization_eq_zero_of_not_prime _ h, h0]
  refine ⟨g.prod (· ^ ·), ?_, fun p => ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hg p hp).ne_zero)
  · rw [Nat.prod_pow_factorization_eq_self hg]
    exact Finsupp.mapRange_apply

private theorem compositeVal {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (p : ℕ) :
    (a^3 * b^4 * c^5).factorization p =
      3 * a.factorization p + 4 * b.factorization p + 5 * c.factorization p := by
  simp [Nat.factorization_mul, ha, hb, hc,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply]

structure Decomposition (n : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  a_ne : a ≠ 0
  b_squarefree : Squarefree b
  c_squarefree : Squarefree c
  bc_coprime : Nat.Coprime b c
  eq_product : n = a^3 * b^4 * c^5

theorem decomposition_exists {n : ℕ} (h : ThreeFull n) : Nonempty (Decomposition n) := by
  obtain ⟨a, ha, hav⟩ := realize n expA (by decide)
  obtain ⟨b, hb, hbv⟩ := realize n expB (by decide)
  obtain ⟨c, hc, hcv⟩ := realize n expC (by decide)
  refine ⟨⟨a,b,c,ha,?_,?_,?_,?_⟩⟩
  · rw [Nat.squarefree_iff_factorization_le_one hb]
    intro p
    rw [hbv, expB]
    split <;> omega
  · rw [Nat.squarefree_iff_factorization_le_one hc]
    intro p
    rw [hcv, expC]
    split <;> omega
  · rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hb) (by decide)
    intro p
    rw [Nat.factorization_gcd hb hc, Finsupp.inf_apply, hbv, hcv, Nat.factorization_one]
    simp only [Finsupp.zero_apply, expB, expC]
    split <;> split <;> simp_all
  · apply Nat.eq_of_factorization_eq h.1 (by positivity)
    intro p
    rw [compositeVal ha hb hc, hav, hbv, hcv]
    exact expSplit (h.2 p)

theorem Decomposition.threeFull {n : ℕ} (d : Decomposition n) : ThreeFull n := by
  have ha := d.a_ne
  have hb := d.b_squarefree.ne_zero
  have hc := d.c_squarefree.ne_zero
  rw [d.eq_product]
  refine ⟨by positivity, fun p => ?_⟩
  rw [compositeVal ha hb hc]
  by_cases h₁ : d.a.factorization p = 0 <;>
    by_cases h₂ : d.b.factorization p = 0 <;>
    by_cases h₃ : d.c.factorization p = 0 <;> omega

theorem Decomposition.valuations {n : ℕ} (d : Decomposition n) (p : ℕ) :
    d.a.factorization p = expA (n.factorization p) ∧
    d.b.factorization p = expB (n.factorization p) ∧
    d.c.factorization p = expC (n.factorization p) := by
  have hb := d.b_squarefree.ne_zero
  have hc := d.c_squarefree.ne_zero
  apply expUnique
  · exact (congrArg (fun x : ℕ => x.factorization p) d.eq_product).trans
      (compositeVal d.a_ne hb hc p)
  · exact d.b_squarefree.natFactorization_le_one p
  · exact d.c_squarefree.natFactorization_le_one p
  · have h := congrArg (fun x : ℕ => x.factorization p) (Nat.coprime_iff_gcd_eq_one.mp d.bc_coprime)
    simp only [Nat.factorization_gcd hb hc, Finsupp.inf_apply, Nat.factorization_one, Finsupp.zero_apply] at h
    change min _ _ = 0 at h
    omega

instance {n : ℕ} : Subsingleton (Decomposition n) := by
  constructor
  intro d e
  have ha := Nat.eq_of_factorization_eq d.a_ne e.a_ne
    (fun p => (d.valuations p).1.trans (e.valuations p).1.symm)
  have hb := Nat.eq_of_factorization_eq d.b_squarefree.ne_zero e.b_squarefree.ne_zero
    (fun p => (d.valuations p).2.1.trans (e.valuations p).2.1.symm)
  have hc := Nat.eq_of_factorization_eq d.c_squarefree.ne_zero e.c_squarefree.ne_zero
    (fun p => (d.valuations p).2.2.trans (e.valuations p).2.2.symm)
  cases d; cases e; cases ha; cases hb; cases hc; rfl

theorem threeFull_iff_unique {n : ℕ} :
    ThreeFull n ↔ ∃! _ : Decomposition n, True := by
  constructor
  · intro h
    obtain ⟨d⟩ := decomposition_exists h
    exact ⟨d, trivial, fun e _ => Subsingleton.elim e d⟩
  · rintro ⟨d, _, _⟩
    exact d.threeFull

/-- Traditional prime-divisor formulation of 3-fullness. -/
theorem threeFull_iff_prime_dvd {n : ℕ} :
    ThreeFull n ↔ 0 < n ∧ ∀ p, p.Prime → p ∣ n → p^3 ∣ n := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨Nat.pos_of_ne_zero hn, fun p hp hd => ?_⟩
    have hpos : n.factorization p ≠ 0 := by
      intro hz
      simpa [hp, hd, hn] using (Nat.factorization_eq_zero_iff n p).mp hz
    have h3 := (h p).resolve_left hpos
    exact (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn).mp
      (by
        intro q
        by_cases hqp : q = p
        · subst q
          rwa [Nat.factorization_pow_self hp]
        · simp [Nat.factorization_pow, hp.factorization, hqp])
  · rintro ⟨hn, h⟩
    refine ⟨hn.ne', fun p => ?_⟩
    by_cases h0 : n.factorization p = 0
    · exact Or.inl h0
    · right
      have hp : p.Prime := by
        by_contra hnp
        exact h0 (Nat.factorization_eq_zero_of_not_prime _ hnp)
      have hd : p ∣ n := by
        by_contra hnd
        exact h0 (Nat.factorization_eq_zero_of_not_dvd hnd)
      have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn.ne').mpr (h p hp hd) p
      rwa [Nat.factorization_pow_self hp] at hv

theorem prime_dvd_iff_unique_decomposition {n : ℕ} :
    (0 < n ∧ ∀ p, p.Prime → p ∣ n → p^3 ∣ n) ↔ ∃! _ : Decomposition n, True :=
  threeFull_iff_prime_dvd.symm.trans threeFull_iff_unique

end CubefullNormalForm
