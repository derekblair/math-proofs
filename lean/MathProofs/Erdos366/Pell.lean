import Mathlib.Tactic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic

/-!
# Pell reduction for a square cyclotomic factor

The recurrences for the coefficients of `(2 + √3)^k` and elementary
descent parametrize all nonnegative solutions of the corresponding Pell
equation. In the square cyclotomic branch, a valuation comparison then
restricts the squarefree part of the first coefficient.
-/

namespace Erdos366

private def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
    let (c, w) := pellPair k
    (2 * c + 3 * w, c + 2 * w)

def pellC (k : ℕ) : ℕ := (pellPair k).1
def pellW (k : ℕ) : ℕ := (pellPair k).2

@[simp] theorem pellC_zero : pellC 0 = 1 := rfl
@[simp] theorem pellW_zero : pellW 0 = 0 := rfl

theorem pellC_succ (k : ℕ) : pellC (k + 1) = 2 * pellC k + 3 * pellW k := rfl
theorem pellW_succ (k : ℕ) : pellW (k + 1) = pellC k + 2 * pellW k := rfl

theorem pell_norm (k : ℕ) : pellC k ^ 2 = 3 * pellW k ^ 2 + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pellC_succ, pellW_succ]
    nlinarith only [ih]

theorem pellC_pos (k : ℕ) : 0 < pellC k := by
  have := pell_norm k
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h] at this
  omega

theorem pell_parity (k : ℕ) :
    pellC k % 2 = (k + 1) % 2 ∧ pellW k % 2 = k % 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pellC_succ, pellW_succ]
    omega

/-- Inverse multiplication by `2 + √3` decreases the second coordinate
until the solution `(1, 0)` is reached. -/
theorem pell_complete {c w : ℕ} (h : c ^ 2 = 3 * w ^ 2 + 1) :
    ∃ t : ℕ, pellC t = c ∧ pellW t = w := by
  induction w using Nat.strong_induction_on generalizing c with
  | h w ih =>
    by_cases hw : w = 0
    · subst w
      exact ⟨0, by rw [pellC_zero]; nlinarith, rfl⟩
    have hwpos : 1 ≤ w := by omega
    have hc : w < c := by nlinarith
    have hlo : 3 * w ≤ 2 * c := by nlinarith
    have hhi : c ≤ 2 * w := by nlinarith
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hlo
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hhi
    have hca : c = 2 * a + 3 * b := by omega
    have hwb : w = a + 2 * b := by omega
    have hab : a ^ 2 = 3 * b ^ 2 + 1 := by
      rw [hca, hwb] at h
      nlinarith only [h]
    obtain ⟨t, ht, ht'⟩ := ih b (by omega) hab
    exact ⟨t + 1, by rw [pellC_succ, ht, ht', hca], by rw [pellW_succ, ht, ht', hwb]⟩

theorem pell_add (m n : ℕ) :
    pellC (m + n) = pellC m * pellC n + 3 * pellW m * pellW n ∧
    pellW (m + n) = pellW m * pellC n + pellC m * pellW n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, pellC_succ (m + n), pellW_succ (m + n), ih.1, ih.2,
      pellC_succ, pellW_succ]
    constructor <;> ring

theorem pellW_odd (j : ℕ) :
    pellW (2 * j + 1) = 1 + 2 * pellC (j + 1) * pellW j := by
  rw [show 2 * j + 1 = j + (j + 1) by omega, (pell_add j (j + 1)).2, pellC_succ, pellW_succ]
  nlinarith only [pell_norm j]

theorem pell_coprime (k : ℕ) : (pellC k).Coprime (pellW k) := by
  apply Nat.coprime_of_dvd
  intro p hp hc hw
  apply hp.not_dvd_one
  have hd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (pow_dvd_pow_of_dvd hc 2)
  rw [pell_norm] at hd
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (pow_dvd_pow_of_dvd hw 2)) 3)).mpr hd

theorem pell_gcd (j : ℕ) :
    (pellC (j + 1)).gcd (pellW j) = Nat.gcd 2 (pellW j) := by
  rw [pellC_succ, Nat.gcd_add_mul_right_left]
  apply Nat.dvd_antisymm
  · have h := Nat.gcd_dvd_right (2 * pellC j) (pellW j)
    exact Nat.dvd_gcd (((pell_coprime j).symm.of_dvd_left h).dvd_of_dvd_mul_right
      (Nat.gcd_dvd_left _ _)) h
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

theorem three_not_dvd_pellC (k : ℕ) : ¬3 ∣ pellC k := by
  intro h
  have hd := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans (pow_dvd_pow_of_dvd h 2)
  rw [pell_norm] at hd
  exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right 3 _)).mpr hd)

/-- Parametrize the cyclotomic factor and recover the two factors of `x-1`. -/
theorem pell_parameter {x z : ℕ} (hx : 2 ≤ x) (hcyc : x ^ 2 + x + 1 = 3 * z ^ 2) :
    ∃ j : ℕ, 1 ≤ j ∧ pellC (2 * j + 1) = 2 * z ∧ 2 * x + 1 = 3 * pellW (2 * j + 1) ∧
      x - 1 = 3 * pellC (j + 1) * pellW j := by
  have hd : 3 ∣ 2 * x + 1 := by
    apply Nat.prime_three.dvd_of_dvd_pow (n := 2)
    apply (Nat.dvd_add_iff_left (dvd_refl 3)).mpr
    exact ⟨4 * z ^ 2, by nlinarith only [hcyc]⟩
  obtain ⟨w, hw⟩ := hd
  have he : (2 * z) ^ 2 = 3 * w ^ 2 + 1 := by
    nlinarith only [hcyc, congrArg (fun n : ℕ => n ^ 2) hw]
  obtain ⟨t, hc, hw'⟩ := pell_complete he
  have hp := (pell_parity t).1
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, t = 2 * j + 1 := ⟨t / 2, by omega⟩
  have hxw := hw.trans (congrArg (3 * ·) hw'.symm)
  have hfac : x - 1 = 3 * pellC (j + 1) * pellW j := by
    rw [pellW_odd] at hxw
    apply Nat.sub_eq_of_eq_add
    nlinarith only [hxw]
  refine ⟨j, ?_, hc, hxw, hfac⟩
  by_contra! h
  rw [show j = 0 by omega, pellW_zero, mul_zero] at hfac
  omega

private theorem cyclotomic_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 3)
    {a : ZMod p} (h : a ^ 2 + a + 1 = 0) : a ≠ 1 ∧ p % 3 = 1 := by
  have hpr : p.Prime := Fact.out
  have ha : a ≠ 0 := by
    intro he
    simp [he] at h
  have h1 : a ≠ 1 := by
    intro he
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      rw [he] at h
      norm_num at h ⊢
      exact h
    exact hp (((Nat.dvd_prime Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp h3)).resolve_left hpr.ne_one)
  refine ⟨h1, ?_⟩
  have h3 : a ^ 3 = 1 := by linear_combination (a - 1) * h
  have ho : orderOf a = 3 := orderOf_eq_prime h3 h1
  have hd := ZMod.orderOf_dvd_card_sub_one ha
  rw [ho, Nat.dvd_iff_mod_eq_zero] at hd
  have := hpr.one_lt
  omega

/-- An odd prime factor of `C_k` supplies a nontrivial cube root of
unity, so it is congruent to one modulo three. -/
theorem pell_odd_prime {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ pellC k) :
    p % 3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := fun he =>
    hp2 (((Nat.dvd_prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp he)).resolve_left hp.ne_one)
  norm_num at h2
  have hp3 : p ≠ 3 := fun he => three_not_dvd_pellC k (he ▸ hd)
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hn := congrArg (Nat.cast : ℕ → ZMod p) (pell_norm k)
  push_cast at hn
  have hw : 3 * (pellW k : ZMod p) ^ 2 + 1 = 0 := by simpa [hzero] using hn.symm
  let a := (3 * (pellW k : ZMod p) - 1) / 2
  have ha : 2 * a = 3 * (pellW k : ZMod p) - 1 := by dsimp [a]; field_simp
  refine (cyclotomic_prime hp3 (a := a) ?_).2
  apply mul_left_cancel₀ (pow_ne_zero 2 h2)
  rw [mul_zero, show (2 : ZMod p) ^ 2 * (a ^ 2 + a + 1) = (2 * a + 1) ^ 2 + 3 by ring, ha]
  linear_combination 3 * hw

private theorem squarefree_dvd_of_prime_dvd {e n : ℕ} (he : Squarefree e)
    (h : ∀ p : ℕ, p.Prime → p ∣ e → p ∣ n) : e ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  apply (Nat.factorization_prime_le_iff_dvd he.ne_zero hn).mp
  intro p hp
  by_cases hd : p ∣ e
  · exact (he.natFactorization_le_one p).trans
      ((hp.dvd_iff_one_le_factorization hn).mp (h p hp hd))
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

/-- Compare valuations at a prime whose only possible odd contribution
on the left comes from the squarefree factor. -/
private theorem squarefree_prime_support {a b e d u p : ℕ}
    (h : a ^ 2 * e * b = d ^ 3 * u ^ 2) (hn : 0 < d ^ 3 * u ^ 2) (he : Squarefree e)
    (hp : p.Prime) (hd : p ∣ e) (hb : ¬p ∣ b) : p ∣ d := by
  by_contra hpd
  have hm : a ^ 2 * e * b ≠ 0 := h.symm ▸ hn.ne'
  have hfac := congrArg (fun n : ℕ => n.factorization p) h
  rw [Nat.factorization_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm),
    Nat.factorization_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hm)) he.ne_zero,
    Nat.factorization_mul (left_ne_zero_of_mul hn.ne') (right_ne_zero_of_mul hn.ne')] at hfac
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hpd, Nat.factorization_eq_zero_of_not_dvd hb,
    Nat.factorization_eq_one_of_squarefree he hp hd] at hfac
  omega

private theorem cube_diff {x : ℕ} (hx : 2 ≤ x) :
    x ^ 3 - 1 = (x ^ 2 + x + 1) * (x - 1) := by
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x by omega)
  rw [hw, Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

/-- Reduction to finitely many possible squarefree parts of a Pell
coefficient. No square-value or least-index theorem is assumed. -/
theorem pell_reduction {x d u z : ℕ} (hx : 2 ≤ x) (hcyc : x ^ 2 + x + 1 = 3 * z ^ 2)
    (heq : x ^ 3 - 1 = d ^ 3 * u ^ 2) :
    ∃ k e y : ℕ, 2 ≤ k ∧ pellC (2 * k - 1) = 2 * z ∧ 2 * x + 1 = 3 * pellW (2 * k - 1) ∧
      x - 1 = 3 * pellC k * pellW (k - 1) ∧ pellC k = y ^ 2 * e ∧ Squarefree e ∧
      e ∣ 2 * d ∧ ∀ p : ℕ, p.Prime → p ∣ e → p ≠ 2 → p ∣ d ∧ p % 3 = 1 := by
  obtain ⟨j, hj, hc, hw, hfac⟩ := pell_parameter hx hcyc
  obtain ⟨e, y, _, _, hey, he⟩ := Nat.sq_mul_squarefree_of_pos (pellC_pos (j + 1))
  have hn : 0 < d ^ 3 * u ^ 2 := by
    rw [← heq, cube_diff hx]
    exact Nat.mul_pos (by positivity) (by omega)
  have hm : (3 * z * y) ^ 2 * e * pellW j = d ^ 3 * u ^ 2 := by
    rw [← heq, cube_diff hx, hfac, hcyc, ← hey]
    ring
  have odd (p : ℕ) (hp : p.Prime) (hd : p ∣ e) (hp2 : p ≠ 2) : p ∣ d ∧ p % 3 = 1 := by
    have hpc : p ∣ pellC (j + 1) := hey ▸ dvd_mul_of_dvd_right hd (y ^ 2)
    have hpw : ¬p ∣ pellW j := by
      intro h
      have hg := Nat.dvd_gcd hpc h
      rw [pell_gcd] at hg
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp
        (hg.trans (Nat.gcd_dvd_left _ _))).resolve_left hp.ne_one)
    exact ⟨squarefree_prime_support hm hn he hp hd hpw, pell_odd_prime hp hp2 hpc⟩
  refine ⟨j + 1, e, y, by omega, ?_, ?_, hfac, hey.symm, he, ?_, odd⟩
  · rwa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  · rwa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  · apply squarefree_dvd_of_prime_dvd he
    intro p hp hd
    by_cases hp2 : p = 2
    · rw [hp2]; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (odd p hp hd hp2).1 _

/-- Only odd primes congruent to one modulo three need to occur in
the finite list of possible squarefree parts. -/
def pellSupport (d : ℕ) := 2 * ∏ p ∈ d.primeFactors with p % 3 = 1, p

theorem dvd_pellSupport {e d : ℕ} (hd : d ≠ 0) (he : Squarefree e)
    (h : ∀ p : ℕ, p.Prime → p ∣ e → p ≠ 2 → p ∣ d ∧ p % 3 = 1) : e ∣ pellSupport d := by
  apply squarefree_dvd_of_prime_dvd he
  intro p hp hpe
  by_cases h2 : p = 2
  · rw [h2]; exact dvd_mul_right _ _
  · obtain ⟨hpd, hmod⟩ := h p hp hpe h2
    have hm : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p)
      (Finset.mem_filter.mpr ⟨hm, hmod⟩)) 2

/-- If the coefficient has no prime factor congruent to one modulo three,
the square cyclotomic branch is automatic. -/
theorem cyclotomic_automatic {x d u : ℕ} (hx : 2 ≤ x) (heq : x ^ 3 - 1 = d ^ 3 * u ^ 2)
    (hd : ∀ p : ℕ, p.Prime → p ∣ d → p % 3 ≠ 1) :
    ∃ z : ℕ, x ^ 2 + x + 1 = 3 * z ^ 2 := by
  obtain ⟨e, z, _, _, hez, he⟩ :=
    Nat.sq_mul_squarefree_of_pos (show 0 < x ^ 2 + x + 1 by positivity)
  have hn : 0 < d ^ 3 * u ^ 2 := by
    rw [← heq, cube_diff hx]
    exact Nat.mul_pos (by positivity) (by omega)
  have hm : z ^ 2 * e * (x - 1) = d ^ 3 * u ^ 2 := by rw [hez, ← cube_diff hx, heq]
  have he3 : e ∣ 3 := by
    apply squarefree_dvd_of_prime_dvd he
    intro p hp hpe
    by_cases hp3 : p = 3
    · exact hp3 ▸ dvd_rfl
    let : Fact p.Prime := ⟨hp⟩
    have hc : p ∣ x ^ 2 + x + 1 := hez ▸ dvd_mul_of_dvd_right hpe (z ^ 2)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hc
    push_cast at hz
    obtain ⟨h1, hmod⟩ := cyclotomic_prime hp3 hz
    have hnot : ¬p ∣ x - 1 := by
      intro h
      have h' := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one] at h'
      exact h1 (sub_eq_zero.mp h')
    exact (hd p hp (squarefree_prime_support hm hn he hp hpe hnot) hmod).elim
  rcases (Nat.dvd_prime Nat.prime_three).mp he3 with h | h
  · rw [h, mul_one] at hez
    rcases le_or_gt z x with hz | hz
    · nlinarith
    · have : x + 1 ≤ z := hz
      nlinarith
  · exact ⟨z, by rw [← hez, h, mul_comm]⟩

/-- The least positive index at which `e` divides the first coefficient. -/
def PellLeast (e k : ℕ) : Prop :=
  0 < k ∧ e ∣ pellC k ∧ ∀ i : ℕ, 0 < i → e ∣ pellC i → k ≤ i

/-- Before the least index the residue pairs are all distinct. Repeating
a pair would give a shorter path to a positive index with first coordinate zero. -/
theorem PellLeast.bound {e k : ℕ} (h : PellLeast e k) (he : 0 < e) : k ≤ e ^ 2 := by
  let : NeZero e := ⟨he.ne'⟩
  let f (i : Fin k) : ZMod e × ZMod e := (pellC i, pellW i)
  have sep (i j : Fin k) (hij : i.val < j.val) (heq : f i = f j) : False := by
    have hc : (pellC i : ZMod e) = pellC j := congrArg Prod.fst heq
    have hw : (pellW i : ZMod e) = pellW j := congrArg Prod.snd heq
    have step (m : ℕ) : (pellC (i + m) : ZMod e) = pellC (j + m) := by
      rw [(pell_add i m).1, (pell_add j m).1]
      push_cast
      rw [hc, hw]
    have hd : e ∣ pellC (i + (k - j.val)) := by
      rw [← ZMod.natCast_eq_zero_iff, step, Nat.add_sub_of_le j.isLt.le,
        ZMod.natCast_eq_zero_iff]
      exact h.2.1
    have := h.2.2 _ (by omega) hd
    omega
  have inj : Function.Injective f := by
    intro i j heq
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (sep i j h heq).elim
    · exact Fin.ext h
    · exact (sep j i h heq.symm).elim
  simpa [ZMod.card, sq] using Fintype.card_le_of_injective f inj

/-- Reconstruct the cube root from the index of the Pell coefficient. -/
def pellX (k : ℕ) : ℕ := (3 * pellW (2 * k - 1) - 1) / 2

theorem pellX_cyclotomic {k : ℕ} (hk : 0 < k) :
    pellX k ^ 2 + pellX k + 1 = 3 * (pellC (2 * k - 1) / 2) ^ 2 := by
  have hp := pell_parity (2 * k - 1)
  have hx : 2 * pellX k + 1 = 3 * pellW (2 * k - 1) := by unfold pellX; omega
  have hz : pellC (2 * k - 1) = 2 * (pellC (2 * k - 1) / 2) := by omega
  nlinarith only [pell_norm (2 * k - 1), congrArg (fun n : ℕ => n ^ 2) hx,
    congrArg (fun n : ℕ => n ^ 2) hz]

private theorem nonsquare_pellC
    (hCohn : ∀ X Y : ℕ, 0 < X → 0 < Y → X ^ 4 = 3 * Y ^ 2 + 1 → X ^ 2 = 2 ∨ X ^ 2 = 7)
    {k y : ℕ} (hk : 0 < k) (hy : pellC k = y ^ 2) : False := by
  have hpos : 0 < y := by
    have := pellC_pos k
    by_contra! h
    rw [hy, Nat.eq_zero_of_le_zero h] at this
    omega
  have hw : 0 < pellW k := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pellW_succ]
    exact Nat.add_pos_left (pellC_pos i) _
  have h4 : y ^ 4 = 3 * pellW k ^ 2 + 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, ← hy, pell_norm]
  rcases hCohn y _ hpos hw h4 with h | h
  · rcases le_or_gt y 1 with h' | h' <;> nlinarith
  · rcases le_or_gt y 2 with h' | h' <;> nlinarith

/-- Conditional finite test for a fixed positive coefficient `d`. The
external inputs are stated as hypotheses. Both specialize to Pell
parameter 3 in M. A. Bennett and G. Walsh, Proc. Amer. Math. Soc. 127
(1999), 3481–3491, https://personal.math.ubc.ca/~bennett/BW-PAMS.pdf.

* `hCohn` is Theorem 1.1 (Cohn), with fundamental solution `2 + √3`.
* `hBW` is the least-index conclusion of Theorem 1.2 for squarefree
  multipliers `e > 1` in the support of this fixed coefficient.

The reverse implication uses only the reconstruction identities. -/
theorem pell_test_iff {d : ℕ} (hd : 0 < d)
    (hCohn : ∀ X Y : ℕ, 0 < X → 0 < Y → X ^ 4 = 3 * Y ^ 2 + 1 → X ^ 2 = 2 ∨ X ^ 2 = 7)
    (hBW : ∀ e k y : ℕ, 1 < e → Squarefree e → e ∣ pellSupport d → 0 < k → 0 < y →
      pellC k = e * y ^ 2 → PellLeast e k) :
    (∃ x u z : ℕ, 2 ≤ x ∧ x ^ 2 + x + 1 = 3 * z ^ 2 ∧ x ^ 3 - 1 = d ^ 3 * u ^ 2) ↔
    ∃ e k : ℕ, 1 < e ∧ e ≤ 2 * d ∧ Squarefree e ∧ e ∣ pellSupport d ∧
      2 ≤ k ∧ k ≤ e ^ 2 ∧ PellLeast e k ∧ IsSquare (pellC k / e) ∧
      2 ≤ pellX k ∧ d ^ 3 ∣ pellX k ^ 3 - 1 ∧ IsSquare ((pellX k ^ 3 - 1) / d ^ 3) := by
  constructor
  · rintro ⟨x, u, z, hx, hcyc, heq⟩
    obtain ⟨k, e, y, hk, _, hw, _, hey, he, hed, hpr⟩ := pell_reduction hx hcyc heq
    have he1 : 1 < e := by
      by_cases h : e = 1
      · rw [h, mul_one] at hey
        exact (nonsquare_pellC hCohn (by omega) hey).elim
      · have := he.ne_zero
        omega
    have hs := dvd_pellSupport hd.ne' he hpr
    have hy : 0 < y := by
      by_contra! h
      have := pellC_pos k
      rw [hey, Nat.eq_zero_of_le_zero h, zero_pow (by decide : 2 ≠ 0), zero_mul] at this
      omega
    have hleast := hBW e k y he1 he hs (by omega) hy (hey.trans (mul_comm _ _))
    have hx' : pellX k = x := by unfold pellX; omega
    refine ⟨e, k, he1, Nat.le_of_dvd (by positivity) hed, he, hs, hk, hleast.bound (by omega),
      hleast, ⟨y, ?_⟩, hx' ▸ hx, ?_, ⟨u, ?_⟩⟩
    · rw [hey, Nat.mul_div_cancel _ (by omega), pow_two]
    · rw [hx', heq]; exact dvd_mul_right _ _
    · rw [hx', heq, Nat.mul_div_cancel_left _ (by positivity), pow_two]
  · rintro ⟨e, k, _, _, _, _, hk, _, _, _, hx, hdiv, u, hu⟩
    refine ⟨pellX k, u, pellC (2 * k - 1) / 2, hx, pellX_cyclotomic (by omega), ?_⟩
    rw [pow_two u, ← hu, Nat.mul_div_cancel' hdiv]

/-- Conditional consequence for coefficients with no prime divisor
congruent to one modulo three. The only possible multiplier above one
is 2, which already divides the first Pell coefficient. The hypotheses
are exactly the two specializations documented in `pell_test_iff`. -/
theorem no_pure_cube_of_no_one_mod_three {d : ℕ} (hd : 0 < d)
    (hCohn : ∀ X Y : ℕ, 0 < X → 0 < Y → X ^ 4 = 3 * Y ^ 2 + 1 → X ^ 2 = 2 ∨ X ^ 2 = 7)
    (hBW : ∀ e k y : ℕ, 1 < e → Squarefree e → e ∣ pellSupport d → 0 < k → 0 < y →
      pellC k = e * y ^ 2 → PellLeast e k)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → p % 3 ≠ 1) {x u : ℕ} (hx : 2 ≤ x) :
    x ^ 3 - 1 ≠ d ^ 3 * u ^ 2 := by
  intro heq
  obtain ⟨z, hz⟩ := cyclotomic_automatic hx heq h
  obtain ⟨e, k, _, _, _, hes, hk, _, hleast, _⟩ :=
    (pell_test_iff hd hCohn hBW).mp ⟨x, u, z, hx, hz, heq⟩
  have hf : (d.primeFactors.filter fun p => p % 3 = 1) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hm, hmod⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp', hpd, _⟩ := Nat.mem_primeFactors.mp hm
    exact h p hp' hpd hmod
  rw [pellSupport, hf, Finset.prod_empty, mul_one] at hes
  have := hleast.2.2 1 (by decide) (show e ∣ pellC 1 from hes)
  omega

end Erdos366
