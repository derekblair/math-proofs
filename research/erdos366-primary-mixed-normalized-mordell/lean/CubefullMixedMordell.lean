import Mathlib.Tactic
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Radical.NatInt

namespace CubefullMixedMordell

open UniqueFactorizationMonoid (radical)

/-- The square-free part d of the lower endpoint and cube-free part q of
the upper endpoint. The transfer itself only needs their positivity. -/
structure Params where
  d : ℕ
  q : ℕ
  d_pos : 0 < d
  q_pos : 0 < q

namespace Params

def D (P : Params) : ℤ := P.d
def Q (P : Params) : ℤ := P.q
def xScale (P : Params) : ℤ := P.D*P.Q
def yScale (P : Params) : ℤ := P.D^2*P.Q
def K (P : Params) : ℤ := P.D^3*P.Q^2

theorem D_pos (P : Params) : 0 < P.D := by unfold D; exact_mod_cast P.d_pos

theorem Q_pos (P : Params) : 0 < P.Q := by unfold Q; exact_mod_cast P.q_pos

theorem xScale_pos (P : Params) : 0 < P.xScale := mul_pos P.D_pos P.Q_pos

theorem yScale_pos (P : Params) : 0 < P.yScale := mul_pos (pow_pos P.D_pos _) P.Q_pos

theorem K_pos (P : Params) : 0 < P.K := mul_pos (pow_pos P.D_pos _) (pow_pos P.Q_pos _)

def Pair (P : Params) (a b : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ P.D ∣ a ∧ (radical P.q : ℤ) ∣ b ∧ P.Q*b^3 = P.D*a^2+1

def Point (P : Params) (X Y : ℤ) : Prop :=
  0 < X ∧ 0 < Y ∧ P.xScale ∣ X ∧ P.yScale ∣ Y ∧
    P.D ∣ Y/P.yScale ∧ (radical P.q : ℤ) ∣ X/P.xScale ∧ Y^2 = X^3-P.K

theorem scale_identity (P : Params) (a b : ℤ) :
    (P.xScale*b)^3 - (P.yScale*a)^2 = P.K*(P.Q*b^3-P.D*a^2) := by
  unfold xScale yScale K
  ring

theorem pair_equation_iff (P : Params) (a b : ℤ) :
    P.Q*b^3 = P.D*a^2+1 ↔ (P.yScale*a)^2 = (P.xScale*b)^3-P.K := by
  have hp := P.scale_identity a b
  constructor
  · intro h
    rw [h] at hp
    linear_combination -hp
  · intro h
    have hcancel : P.K * (P.Q*b^3-P.D*a^2) = P.K*1 := by
      linear_combination -hp - h
    have hdiff := mul_left_cancel₀ (ne_of_gt P.K_pos) hcancel
    omega

theorem forward {P : Params} {a b : ℤ} (h : P.Pair a b) :
    P.Point (P.xScale*b) (P.yScale*a) ∧
      (P.yScale*a)/P.yScale = a ∧ (P.xScale*b)/P.xScale = b := by
  obtain ⟨ha,hb,hd,hq,he⟩ := h
  have hA := Int.mul_ediv_cancel_left a (ne_of_gt P.yScale_pos)
  have hB := Int.mul_ediv_cancel_left b (ne_of_gt P.xScale_pos)
  refine ⟨⟨mul_pos P.xScale_pos hb, mul_pos P.yScale_pos ha, ⟨b,rfl⟩,
    ⟨a,rfl⟩, ?_, ?_, (P.pair_equation_iff a b).mp he⟩, hA, hB⟩
  · rwa [hA]
  · rwa [hB]

theorem reverse {P : Params} {X Y : ℤ} (h : P.Point X Y) :
    P.Pair (Y/P.yScale) (X/P.xScale) ∧
      P.xScale*(X/P.xScale) = X ∧ P.yScale*(Y/P.yScale) = Y := by
  obtain ⟨hX,hY,⟨b,rfl⟩,⟨a,rfl⟩,hd,hq,he⟩ := h
  have hA := Int.mul_ediv_cancel_left a (ne_of_gt P.yScale_pos)
  have hB := Int.mul_ediv_cancel_left b (ne_of_gt P.xScale_pos)
  rw [hA,hB] at ⊢
  rw [hA] at hd
  rw [hB] at hq
  exact ⟨⟨pos_of_mul_pos_right hY P.yScale_pos.le, pos_of_mul_pos_right hX P.xScale_pos.le,
    hd,hq,(P.pair_equation_iff a b).mpr he⟩,rfl,rfl⟩

theorem exists_iff (P : Params) : (∃ a b, P.Pair a b) ↔ ∃ X Y, P.Point X Y := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨_,_,(forward h).1⟩
  · rintro ⟨X,Y,h⟩
    exact ⟨_,_,(reverse h).1⟩

theorem recovered_endpoints {P : Params} {X Y : ℤ} (h : P.Point X Y) :
    let U := P.D*(Y/P.yScale)^2
    let V := P.Q*(X/P.xScale)^3
    0 < U ∧ 0 < V ∧ V = U+1 := by
  obtain ⟨ha,hb,_,_,he⟩ := (reverse h).1
  exact ⟨mul_pos P.D_pos (pow_pos ha _),mul_pos P.Q_pos (pow_pos hb _),he⟩

/-- The residual coefficients of an actual recovered pair are automatically
coprime, as every common divisor divides the signed gap 1. -/
theorem coprime_of_pair {P : Params} {a b : ℤ} (h : P.Pair a b) :
    Nat.Coprime P.d P.q := by
  have hd : (P.d.gcd P.q : ℤ) ∣ P.D := by
    unfold D
    exact_mod_cast Nat.gcd_dvd_left P.d P.q
  have hq : (P.d.gcd P.q : ℤ) ∣ P.Q := by
    unfold Q
    exact_mod_cast Nat.gcd_dvd_right P.d P.q
  have hdiv := dvd_sub (dvd_mul_of_dvd_left hq (b^3)) (dvd_mul_of_dvd_left hd (a^2))
  obtain ⟨_,_,_,_,he⟩ := h
  have h1 : (P.d.gcd P.q : ℤ) ∣ (1 : ℤ) := by
    convert hdiv using 1
    omega
  have hn : P.d.gcd P.q ∣ 1 := by exact_mod_cast h1
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hn)

/-- If d is squarefree, q is cube-free, and their supports do not overlap,
all valuations of the positive Mordell constant d³q² are at most four. -/
theorem K_factorization_le_four (P : Params) (hd : Squarefree P.d)
    (hq : ∀ p, P.q.factorization p ≤ 2) (hc : Nat.Coprime P.d P.q) (p : ℕ) :
    (P.d^3*P.q^2).factorization p ≤ 4 := by
  have hd0 := P.d_pos.ne'
  have hq0 := P.q_pos.ne'
  have hbound := hd.natFactorization_le_one p
  have hval := hq p
  have hgc := congrArg (fun n : ℕ => n.factorization p) (Nat.coprime_iff_gcd_eq_one.mp hc)
  simp only [Nat.factorization_gcd hd0 hq0, Finsupp.inf_apply, Nat.factorization_one,
    Finsupp.zero_apply] at hgc
  change min _ _ = 0 at hgc
  simp only [Nat.factorization_mul (pow_ne_zero _ hd0) (pow_ne_zero _ hq0),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  omega

/-- For every prime p, even the stronger fifth power is excluded. -/
theorem no_prime_fifth_power (P : Params) (hd : Squarefree P.d)
    (hq : ∀ p, P.q.factorization p ≤ 2) (hc : Nat.Coprime P.d P.q)
    {p : ℕ} (hp : p.Prime) : ¬ p^5 ∣ P.d^3*P.q^2 := by
  intro h
  have hn : P.d^3*P.q^2 ≠ 0 := mul_ne_zero
    (pow_ne_zero _ P.d_pos.ne') (pow_ne_zero _ P.q_pos.ne')
  have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn).mpr h p
  rw [Nat.factorization_pow_self hp] at hv
  have hl := K_factorization_le_four P hd hq hc p
  omega

theorem no_prime_sixth_power (P : Params) (hd : Squarefree P.d)
    (hq : ∀ p, P.q.factorization p ≤ 2) (hc : Nat.Coprime P.d P.q)
    {p : ℕ} (hp : p.Prime) : ¬ p^6 ∣ P.d^3*P.q^2 :=
  fun h => no_prime_fifth_power P hd hq hc hp ((pow_dvd_pow p (by decide : 5 ≤ 6)).trans h)

/-- A positive q is cube-free exactly when no prime cube divides it. -/
theorem cube_free_iff (P : Params) :
    (∀ p, P.q.factorization p ≤ 2) ↔ ∀ p, p.Prime → ¬ p^3 ∣ P.q := by
  have hn := P.q_pos.ne'
  constructor
  · intro h p hp hd
    have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn).mpr hd p
    rw [Nat.factorization_pow_self hp] at hv
    have hb := h p
    omega
  · intro h p
    by_cases hp : p.Prime
    · by_contra hval
      apply h p hp
      apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn).mp
      intro j
      by_cases he : j = p
      · subst j
        rw [Nat.factorization_pow_self hp]
        omega
      · simp [Nat.factorization_pow, hp.factorization, he]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- In particular no nontrivial natural sixth power divides the modulus
of the negative Mordell constant. -/
theorem sixth_power_free (P : Params) (hd : Squarefree P.d)
    (hq : ∀ p, p.Prime → ¬ p^3 ∣ P.q) (hc : Nat.Coprime P.d P.q)
    {m : ℕ} (hm : m^6 ∣ P.d^3*P.q^2) : m = 1 := by
  by_contra h
  have hp := Nat.minFac_prime h
  have hdiv := pow_dvd_pow_of_dvd (Nat.minFac_dvd m) 6
  exact no_prime_sixth_power P hd (P.cube_free_iff.mpr hq) hc hp (hdiv.trans hm)

end Params
end CubefullMixedMordell
