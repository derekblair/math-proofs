import MathProofs.DyadicRank.Bits
import MathProofs.DyadicRank.RemainderTree

/-! Division by Newton iteration on an implemented multiplication. The
reciprocal `⌊4^n/a⌋` of an `n`-bit word `a` comes from the reciprocal of
its top `⌈n/2⌉` bits by one Newton step, which falls short by at most
eight units, and comparisons add the missing units. Dividing `x` by
`q` multiplies `x` by the reciprocal of `q` shifted to
`bits q + bits x` bits, which misses the quotient by at most one. For a
multiplication at a charge `M` that is a `Batch.Rate`, the reciprocal
costs at most `M (32 n) + 136 n` cells, and a division costs at most
`rate M S = M (36 S) + 144 S` cells for operands of total length `S`,
again a rate. Adders are counted in full-adder cells of `Bits.adc`.
Shifts, constants, complemented operands, the bit lengths of the
operands and word selection are wiring outside the count. -/
namespace DyadicRank

namespace Batch

/-- A division routine attaining the charge `D`: for a positive divisor it
returns the remainder within `D` of the total bit length. -/
structure Divider (D : ℕ → ℕ) where
  run : ℕ → ℕ → ℕ × ℕ
  spec : ∀ x q, 0 < q → (run x q).1 = x % q ∧ (run x q).2 ≤ D (bits x + bits q)

end Batch

namespace Newton
open Batch Bits

/-- One Newton step for the reciprocal, on integers. -/
theorem core {P T a b t r c : ℤ} (hP : 0 < P) (hT : 2 ≤ T) (hPT : P ≤ T)
    (ha : a = P*b + t) (ht0 : 0 ≤ t) (htP : t < P)
    (hlo : P*T ≤ 2*a) (hhi : a < P*T)
    (hbr : b*r ≤ T*T) (hbr' : T*T < b*(r+1)) (hr : r ≤ 2*T) (hr0 : 0 < r)
    (hc : c*(T*T) ≤ a*(r*r)) (hc' : a*(r*r) < (c+1)*(T*T)) :
    c + 1 ≤ 2*P*r ∧ 0 < (P*T)^2 - a*(2*P*r - (c+1)) ∧
      (P*T)^2 - a*(2*P*r - (c+1)) < 9*a := by
  have hT0 : 0 < T := by omega
  have hQ : 0 < T*T := mul_pos hT0 hT0
  have ha0 : 0 < a := by
    have := mul_pos hP hT0
    omega
  have h2T : 2*T ≤ T*T := mul_le_mul_of_nonneg_right hT hT0.le
  have h₁ : t*r < P*r := mul_lt_mul_of_pos_right htP hr0
  have h₂ : P*r ≤ P*(T*T) := mul_le_mul_of_nonneg_left (hr.trans h2T) hP.le
  have h₃ : P*(b*r) ≤ P*(T*T) := mul_le_mul_of_nonneg_left hbr hP.le
  have har : a*r < 2*P*(T*T) := by
    have e : a*r = P*(b*r) + t*r := by rw [ha]; ring
    rw [e]
    linarith
  have hc1 : c + 1 ≤ 2*P*r := by
    have h₄ : a*r*r < 2*P*(T*T)*r := mul_lt_mul_of_pos_right har hr0
    have h₅ : c*(T*T) < (2*P*r)*(T*T) := by
      calc c*(T*T) ≤ a*(r*r) := hc
        _ = a*r*r := by ring
        _ < 2*P*(T*T)*r := h₄
        _ = (2*P*r)*(T*T) := by ring
    have : c < 2*P*r := lt_of_mul_lt_mul_right h₅ hQ.le
    omega
  refine ⟨hc1, ?_⟩
  have key : (T*T)*((P*T)^2 - a*(2*P*r - (c+1))) =
      (P*(T*T) - a*r)^2 + a*((c+1)*(T*T) - a*(r*r)) := by ring
  have e : P*(T*T) - a*r = P*(T*T - b*r) - t*r := by rw [ha]; ring
  have u₀ : 0 ≤ T*T - b*r := by linarith
  have u₁ : T*T - b*r < b := by linarith
  have hbP : P*b ≤ a := by linarith
  have v₀ : 0 ≤ P*(T*T - b*r) := mul_nonneg hP.le u₀
  have v₁ : P*(T*T - b*r) < P*b := mul_lt_mul_of_pos_left u₁ hP
  have w₀ : 0 ≤ t*r := mul_nonneg ht0 hr0.le
  have w₁ : t*r < 2*P*T := by
    have : P*r ≤ P*(2*T) := mul_le_mul_of_nonneg_left hr hP.le
    linarith
  have lo : -(2*P*T) < P*(T*T) - a*r := by rw [e]; linarith
  have hi : P*(T*T) - a*r < 2*P*T := by rw [e]; linarith
  have sq : (P*(T*T) - a*r)^2 < (2*P*T)^2 := sq_lt_sq' lo hi
  have hPP : P*P ≤ 2*a := le_trans (mul_le_mul_of_nonneg_left hPT hP.le) hlo
  have hs : (P*(T*T) - a*r)^2 < 8*a*(T*T) := by
    have : (2*P*T)^2 = 4*(P*P)*(T*T) := by ring
    have h₆ : 4*(P*P)*(T*T) ≤ 4*(2*a)*(T*T) :=
      mul_le_mul_of_nonneg_right (by linarith) hQ.le
    linarith
  have hd₀ : 0 < (c+1)*(T*T) - a*(r*r) := by linarith
  have hd₁ : (c+1)*(T*T) - a*(r*r) ≤ T*T := by linarith
  have m₀ : 0 < a*((c+1)*(T*T) - a*(r*r)) := mul_pos ha0 hd₀
  have m₁ : a*((c+1)*(T*T) - a*(r*r)) ≤ a*(T*T) := mul_le_mul_of_nonneg_left hd₁ ha0.le
  have sq0 : 0 ≤ (P*(T*T) - a*r)^2 := sq_nonneg _
  constructor
  · have : 0 < (T*T)*((P*T)^2 - a*(2*P*r - (c+1))) := by rw [key]; linarith
    exact pos_of_mul_pos_right this hQ.le
  · have : (T*T)*((P*T)^2 - a*(2*P*r - (c+1))) < (T*T)*(9*a) := by
      rw [key]
      have : (T*T)*(9*a) = 8*a*(T*T) + a*(T*T) := by ring
      linarith
    exact lt_of_mul_lt_mul_left this hQ.le


/-- The top `k` bits `⌊a/2^h⌋` of an `(h+k)`-bit word with `k ≥ 1` form a `k`-bit word. -/
theorem top {h k a : ℕ} (hk1 : 1 ≤ k) (h₁ : 2^(h+k) ≤ 2*a) (h₂ : a < 2^(h+k)) :
    2^k ≤ 2 * (a / 2^h) ∧ a / 2^h < 2^k := by
  have hP0 : 0 < 2^h := by positivity
  have hPT : 2^h * 2^k = 2^(h+k) := by rw [← pow_add]
  have hab : 2^h * (a / 2^h) + a % 2^h = a := Nat.div_add_mod a (2^h)
  have htP : a % 2^h < 2^h := Nat.mod_lt a hP0
  refine ⟨?_, Nat.div_lt_of_lt_mul (by rw [hPT]; exact h₂)⟩
  have h₃ : 2^h * 2^k < 2^h * (2 * (a / 2^h) + 2) := by
    calc 2^h * 2^k ≤ 2 * a := by rw [hPT]; exact h₁
      _ = 2 * (2^h * (a / 2^h) + a % 2^h) := by rw [hab]
      _ < 2 * (2^h * (a / 2^h) + 2^h) := by omega
      _ = 2^h * (2 * (a / 2^h) + 2) := by ring
  have h₄ := Nat.lt_of_mul_lt_mul_left h₃
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ] at h₄ ⊢
  omega

/-- The Newton step on natural numbers, at `n = h + k` bits with `h ≤ k`.
With `b = ⌊a/2^h⌋`, `r = ⌊4^k/b⌋` and `c = ⌊a r^2/4^k⌋`, the value
`R = 2^(h+1) r - c - 1` satisfies `a R < 4^n < a (R + 9)`, and `r ≤ 2^(k+1)`. -/
theorem step {h k a : ℕ} (hhk : h ≤ k) (hk1 : 1 ≤ k) (h₁ : 2^(h+k) ≤ 2*a)
    (h₂ : a < 2^(h+k)) :
    let r := 4^k / (a / 2^h)
    let c := a * (r * r) / 4^k
    r ≤ 2^(k+1) ∧ c + 1 ≤ 2^(h+1) * r ∧ a * (2^(h+1) * r - (c+1)) < 4^(h+k) ∧
      4^(h+k) < a * (2^(h+1) * r - (c+1) + 9) := by
  intro r c
  obtain ⟨hb2, hbT⟩ := top hk1 h₁ h₂
  set P := 2^h with hP
  set T := 2^k with hT
  have hPT : P * T = 2^(h+k) := by rw [hP, hT, ← pow_add]
  have hQ : 4^k = T * T := by rw [hT, ← mul_pow]; norm_num
  have h4n : 4^(h+k) = (P*T)^2 := by
    rw [hPT, ← pow_mul, show (4:ℕ) = 2^2 by norm_num, ← pow_mul, mul_comm]
  have hP2 : 2^(h+1) = 2 * P := by rw [pow_succ, mul_comm]
  have hPle : P ≤ T := Nat.pow_le_pow_right (by norm_num) hhk
  have hT2 : 2 ≤ T := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk1
    rw [pow_one] at this
    exact this
  have hP0 : 0 < P := by positivity
  set b := a / P with hb
  set t := a % P with ht
  have hab : P * b + t = a := Nat.div_add_mod a P
  have htP : t < P := Nat.mod_lt a hP0
  have hb0 : 0 < b := by omega
  have hr : r = T * T / b := by rw [← hQ]
  have hbr : b * r ≤ T * T := by rw [hr]; exact Nat.mul_div_le (T*T) b
  have hbr' : T * T < b * (r + 1) := by rw [hr]; exact Nat.lt_mul_div_succ (T*T) hb0
  have hr2 : r ≤ 2 * T := by
    have h₃ : T * r ≤ T * (2 * T) := by
      calc T * r ≤ 2 * b * r := Nat.mul_le_mul_right r hb2
        _ = 2 * (b * r) := by ring
        _ ≤ 2 * (T * T) := Nat.mul_le_mul_left 2 hbr
        _ = T * (2 * T) := by ring
    exact Nat.le_of_mul_le_mul_left h₃ (by omega)
  have hr0 : 0 < r := by
    rw [hr]
    exact Nat.div_pos (hbT.le.trans (Nat.le_mul_of_pos_left T (by omega))) hb0
  have hc : c = a * (r * r) / (T * T) := by rw [← hQ]
  have hcl : c * (T * T) ≤ a * (r * r) := by rw [hc]; exact Nat.div_mul_le_self _ _
  have hcr : a * (r * r) < (c + 1) * (T * T) := by
    rw [hc, mul_comm _ (T*T)]
    exact Nat.lt_mul_div_succ _ (by positivity)
  obtain ⟨i₁, i₂, i₃⟩ := core (P := (P:ℤ)) (T := (T:ℤ)) (a := (a:ℤ)) (b := (b:ℤ)) (t := (t:ℤ))
    (r := (r:ℤ)) (c := (c:ℤ)) (by exact_mod_cast hP0) (by exact_mod_cast hT2)
    (by exact_mod_cast hPle) (by exact_mod_cast hab.symm) (by positivity) (by exact_mod_cast htP)
    (by exact_mod_cast (hPT ▸ h₁ : P * T ≤ 2 * a)) (by exact_mod_cast (hPT ▸ h₂ : a < P * T))
    (by exact_mod_cast hbr) (by exact_mod_cast hbr') (by exact_mod_cast hr2)
    (by exact_mod_cast hr0) (by exact_mod_cast hcl) (by exact_mod_cast hcr)
  have j₁ : c + 1 ≤ 2 * P * r := by exact_mod_cast i₁
  have e₁ : (((2 * P * r - (c + 1) : ℕ)) : ℤ) = 2 * (P:ℤ) * r - (c + 1) := by
    rw [Nat.cast_sub j₁]
    push_cast
    ring
  rw [hP2, h4n]
  refine ⟨by rw [pow_succ]; omega, j₁, ?_, ?_⟩
  · have : ((a * (2 * P * r - (c + 1)) : ℕ) : ℤ) < (((P * T)^2 : ℕ) : ℤ) := by
      push_cast
      rw [e₁]
      linarith
    exact_mod_cast this
  · have : (((P * T)^2 : ℕ) : ℤ) < ((a * (2 * P * r - (c + 1) + 9) : ℕ) : ℤ) := by
      push_cast
      rw [e₁]
      linarith
    exact_mod_cast this

/-- Add `⌊e/a⌋` units to `r` and keep `e % a`, in at most `j` rounds. A
round subtracts `a` from `e` in `b` columns, whose carry decides `a ≤ e`,
and increments `r` in `b` columns. -/
def fix (b a : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, r, e => (r, e, 0)
  | j+1, r, e =>
    let d := adc b e (2^b - 1 - a) 1
    if 2^b ≤ d.1 then
      let i := adc b r 0 1
      let f := fix b a j i.1 (d.1 % 2^b)
      (f.1, f.2.1, d.2 + i.2 + f.2.2)
    else (r, e, d.2)

theorem fix_spec (b a : ℕ) (ha : 0 < a) (hab : a < 2^b) :
    ∀ j r e, e < 2^b → r + j < 2^b → e / a ≤ j →
      (fix b a j r e).1 = r + e / a ∧ (fix b a j r e).2.1 = e % a ∧
        (fix b a j r e).2.2 ≤ (2*j+1)*b
  | 0, r, e, _, _, hj => by
    have he : e < a := by
      by_contra h
      have := Nat.div_pos (not_lt.mp h) ha
      omega
    simp [fix, Nat.div_eq_of_lt he, Nat.mod_eq_of_lt he]
  | j+1, r, e, he, hr, hj => by
    have hd := adc_spec b e (2^b - 1 - a) 1 he (by omega) (by decide)
    by_cases hae : a ≤ e
    · obtain ⟨e', rfl⟩ : ∃ e', e = e' + a := ⟨e - a, by omega⟩
      have hc : 2^b ≤ e' + a + (2^b - 1 - a) + 1 := by omega
      have hm : (e' + a + (2^b - 1 - a) + 1) % 2^b = e' := by
        rw [show e' + a + (2^b - 1 - a) + 1 = e' + 2^b by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hi := adc_spec b r 0 1 (by omega) (by positivity) (by decide)
      have hq : (e' + a) / a = e' / a + 1 := Nat.add_div_right e' ha
      obtain ⟨h₁, h₂, h₃⟩ := fix_spec b a ha hab j (r + 0 + 1) e' (by omega) (by omega)
        (by omega)
      simp only [fix, hd, hc, ite_true, hi, hm]
      refine ⟨by rw [h₁, hq]; ring, by rw [h₂, Nat.add_mod_right], ?_⟩
      have : (2 * (j+1) + 1) * b = b + b + (2*j+1)*b := by ring
      omega
    · have hc : ¬ 2^b ≤ e + (2^b - 1 - a) + 1 := by omega
      have he' : e < a := by omega
      simp only [fix, hd, hc, ite_false]
      refine ⟨by rw [Nat.div_eq_of_lt he']; ring, (Nat.mod_eq_of_lt he').symm, ?_⟩
      have : (2 * (j+1) + 1) * b = b + (2*j+2)*b := by ring
      omega


variable {M : ℕ → ℕ}

/-- One level of `recip` at `n = h + k` bits. From the reciprocal `r` of
the top `k` bits of `a`, form the Newton value `2^(h+1) r - ⌊a r^2/4^k⌋ - 1`
in `n+3` columns, subtract `a` times it from `4^n` in `2n+1` columns and
add the at most eight missing units with `fix`. -/
def newton (m : Multiplier M) (h k a r : ℕ) : ℕ × ℕ :=
  let s := m.mul r r
  let t := m.mul a s.1
  let u := adc (h+k+3) (2^(h+1) * r) (2^(h+k+3) - 1 - t.1 / 4^k) 0
  let v := m.mul a (u.1 % 2^(h+k+3))
  let e := adc (2*(h+k)+1) (4^(h+k)) (2^(2*(h+k)+1) - 1 - v.1) 1
  let f := fix (h+k+4) a 8 (u.1 % 2^(h+k+3)) (e.1 % 2^(2*(h+k)+1))
  (f.1, s.2 + t.2 + u.2 + v.2 + e.2 + f.2.2)

theorem newton_spec (hM : Rate M) (m : Multiplier M) {h k a : ℕ} (hhk : h ≤ k) (hk1 : 1 ≤ k)
    (h₁ : 2^(h+k) ≤ 2*a) (h₂ : a < 2^(h+k)) :
    (newton m h k a (4^k / (a / 2^h))).1 = 4^(h+k) / a ∧
    (newton m h k a (4^k / (a / 2^h))).2 ≤ M (4*k + 3*(h+k) + 10) + (20*(h+k) + 72) := by
  obtain ⟨hr, hc, hlo, hhi⟩ := step hhk hk1 h₁ h₂
  unfold newton
  set r := 4^k / (a / 2^h) with hrdef
  obtain ⟨s₁, s₂⟩ := m.mul_spec r r
  obtain ⟨t₁, t₂⟩ := m.mul_spec a (r * r)
  simp only [s₁, t₁]
  set c := a * (r * r) / 4^k with hcdef
  set n := h + k with hn
  set R := 2^(h+1) * r - (c+1) with hR
  clear_value R c n r
  have ha0 : 0 < a := by
    have := Nat.one_le_two_pow (n := n)
    omega
  have hpn : 2^(h+1) * 2^(k+1) = 2^(n+2) := by rw [← pow_add]; congr 1; omega
  have hrr : 2^(h+1) * r ≤ 2^(n+2) := hpn ▸ Nat.mul_le_mul_left _ hr
  have hb3 : 2^(n+3) = 2 * 2^(n+2) := by rw [pow_succ]; ring
  have hb4 : 2^(n+4) = 4 * 2^(n+2) := by rw [pow_succ, pow_succ]; ring
  have hn2 : 2^(n+2) = 4 * 2^n := by rw [pow_succ, pow_succ]; ring
  have h4 : 4^n = 2^n * 2^n := by rw [← mul_pow]; norm_num
  have h2n : 2^(2*n+1) = 2 * (2^n * 2^n) := by rw [pow_succ, two_mul, pow_add]; ring
  have hRle : R ≤ 2^(n+2) := by rw [hR]; exact (Nat.sub_le _ _).trans hrr
  have hR1 : R < 2^(n+1) := by
    have : 2^n * R < 2^n * 2^(n+1) := by
      calc 2^n * R ≤ 2 * a * R := Nat.mul_le_mul_right R h₁
        _ = 2 * (a * R) := by ring
        _ < 2 * 4^n := by omega
        _ = 2^n * 2^(n+1) := by rw [h4, pow_succ]; ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hp3 : 0 < 2^(n+3) := by positivity
  have hu := adc_spec (n+3) (2^(h+1) * r) (2^(n+3) - 1 - c) 0 (by omega) (by omega) (by decide)
  have hum : (2^(h+1) * r + (2^(n+3) - 1 - c) + 0) % 2^(n+3) = R := by
    rw [show 2^(h+1) * r + (2^(n+3) - 1 - c) + 0 = R + 2^(n+3) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp only [hu, hum]
  obtain ⟨v₁, v₂⟩ := m.mul_spec a R
  have he := adc_spec (2*n+1) (4^n) (2^(2*n+1) - 1 - a * R) 1 (by omega) (by omega) (by decide)
  have hem : (4^n + (2^(2*n+1) - 1 - a * R) + 1) % 2^(2*n+1) = 4^n - a * R := by
    rw [show 4^n + (2^(2*n+1) - 1 - a * R) + 1 = 4^n - a * R + 2^(2*n+1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [v₁, he, hem]
  have h9 : a * (R + 9) = a * R + a * 9 := by ring
  have hea : (4^n - a * R) / a ≤ 8 := by
    have : 4^n - a * R < a * 9 := by omega
    have := Nat.div_lt_of_lt_mul this
    omega
  have ha4 : a < 2^(n+4) := by omega
  have he4 : 4^n - a * R < 2^(n+4) := by
    have : 4^n - a * R < 9 * a := by omega
    omega
  obtain ⟨f₁, -, f₃⟩ := fix_spec (n+4) a ha0 ha4 8 R (4^n - a * R) he4 (by omega) hea
  have hval : R + (4^n - a * R) / a = 4^n / a := by
    have e : 4^n = (4^n - a * R) + a * R := by omega
    conv_rhs => rw [e]
    rw [Nat.add_mul_div_left _ _ ha0, add_comm]
  have br : bits r ≤ k + 2 := bits_le (by
    have : 0 < 2^(k+1) := by positivity
    rw [pow_succ]; omega)
  have brr : bits (r * r) ≤ 2 * k + 4 := (bits_mul r r).trans (by omega)
  have ba : bits a ≤ n := bits_le h₂
  have bR : bits R ≤ n + 1 := bits_le hR1
  have m₁ : M (bits r + bits r) + M (bits a + bits (r * r)) + M (bits a + bits R) ≤
      M (4*k + 3*n + 10) := by
    have := hM.super (bits r + bits r) (bits a + bits (r * r))
    have := hM.super (bits r + bits r + (bits a + bits (r * r))) (bits a + bits R)
    have := hM.mono (show bits r + bits r + (bits a + bits (r * r)) + (bits a + bits R) ≤
      4*k + 3*n + 10 by omega)
    omega
  refine ⟨by rw [f₁, hval], ?_⟩
  omega

/-- The reciprocal `⌊4^n/a⌋` of a word with `2^(n-1) ≤ a < 2^n`, with its
cells and a budget of `f ≥ n` levels: one Newton level on the reciprocal
of the top `⌈n/2⌉` bits. -/
def recipAt (m : Multiplier M) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, _ => (4^n, 0)
  | f+1, n, a =>
    if n ≤ 1 then (4^n, 0)
    else
      let r := recipAt m f (n - n/2) (a / 2^(n/2))
      let s := newton m (n/2) (n - n/2) a r.1
      (s.1, r.2 + s.2)

/-- The reciprocal with a budget of `n` levels. -/
def recip (m : Multiplier M) (n a : ℕ) : ℕ × ℕ := recipAt m n n a

theorem recipAt_spec (hM : Rate M) (m : Multiplier M) :
    ∀ f n a, n ≤ f → 2^n ≤ 2*a → a < 2^n →
      (recipAt m f n a).1 = 4^n / a ∧ (recipAt m f n a).2 ≤ M (32*n) + 136*n
  | 0, n, a, hf, h₁, h₂ => by
    obtain rfl : n = 0 := by omega
    simp at h₁ h₂
    omega
  | f+1, n, a, hf, h₁, h₂ => by
    rw [recipAt]
    by_cases hn : n ≤ 1
    · rw [ite_eq_left hn]
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · simp at h₁ h₂; omega
      · have : a = 1 := by simp at h₁ h₂; omega
        subst this
        simp
    · rw [ite_eq_right hn]
      have hn' : n / 2 + (n - n / 2) = n := by omega
      have hh : n / 2 ≤ n - n / 2 := by omega
      have hk : 1 ≤ n - n / 2 := by omega
      rw [← hn'] at h₁ h₂
      obtain ⟨b₁, b₂⟩ := top hk h₁ h₂
      obtain ⟨i₁, i₂⟩ := recipAt_spec hM m f (n - n/2) (a / 2^(n/2)) (by omega) b₁ b₂
      obtain ⟨n₁, n₂⟩ := newton_spec hM m hh hk h₁ h₂
      simp only [i₁]
      rw [hn'] at n₁ n₂
      refine ⟨n₁, ?_⟩
      have := hM.super (32 * (n - n/2)) (4 * (n - n/2) + 3 * n + 10)
      have := hM.mono (show 32 * (n - n/2) + (4 * (n - n/2) + 3 * n + 10) ≤ 32 * n by omega)
      omega

theorem recip_spec (hM : Rate M) (m : Multiplier M) (n a : ℕ) (h₁ : 2^n ≤ 2*a) (h₂ : a < 2^n) :
    (recip m n a).1 = 4^n / a ∧ (recip m n a).2 ≤ M (32*n) + 136*n :=
  recipAt_spec hM m n n a le_rfl h₁ h₂

/-- A positive word has `2^(bits q - 1) ≤ q`, with `bits q ≥ 1`. -/
theorem bits_lo {q : ℕ} (hq : 0 < q) : 1 ≤ bits q ∧ 2^bits q ≤ 2*q := by
  have h1 : 1 < q + 1 := by omega
  have hp := Nat.clog_pos (by decide : 1 < 2) h1
  have hl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h1
  unfold bits
  refine ⟨hp, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 (q+1) = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hp).symm⟩
  rw [hj] at hl ⊢
  rw [Nat.pred_succ] at hl
  rw [pow_succ]
  omega

/-- Multiplying by `⌊Z/q⌋` and shifting by `Z > x` misses `⌊x/q⌋` by at most one. -/
theorem approx {x q Z : ℕ} (hq : 0 < q) (hx : x < Z) :
    x * (Z / q) / Z * q ≤ x ∧ x < (x * (Z / q) / Z + 2) * q := by
  set ρ := Z / q with hρ
  set y := x * ρ / Z with hy
  have hZ : 0 < Z := by omega
  have h₁ : q * ρ ≤ Z := Nat.mul_div_le Z q
  have h₂ : Z < q * (ρ + 1) := Nat.lt_mul_div_succ Z hq
  have h₃ : y * Z ≤ x * ρ := Nat.div_mul_le_self _ _
  have h₄ : x * ρ < Z * (y + 1) := Nat.lt_mul_div_succ _ hZ
  clear_value y ρ
  constructor
  · have : y * q * Z ≤ x * Z := by
      calc y * q * Z = (y * Z) * q := by ring
        _ ≤ (x * ρ) * q := Nat.mul_le_mul_right q h₃
        _ = x * (q * ρ) := by ring
        _ ≤ x * Z := Nat.mul_le_mul_left x h₁
    exact Nat.le_of_mul_le_mul_right this hZ
  · have a₁ : x * ρ * q < Z * (y + 1) * q := Nat.mul_lt_mul_of_pos_right h₄ hq
    have a₂ : x * q < Z * q := Nat.mul_lt_mul_of_pos_right hx hq
    have a₃ : x * (Z + 1) ≤ x * (q * ρ + q) := Nat.mul_le_mul_left x (by rw [mul_add] at h₂; omega)
    have : x * Z < (y + 2) * q * Z := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right this

/-- `⌊x/q⌋` and `x mod q` for `q > 0`, with the cells. With `N = bits q` and
`K = bits x`, the reciprocal of `q·2^K` at `N+K` bits is `⌊2^(2N+K)/q⌋`.
Multiplying it by `x` and shifting gives a quotient short by at most one.
A product and a subtraction in `K+1` columns give its remainder, and one
subtraction in `N+1` columns and an increment in `K+1` columns correct
both. -/
def divmod (m : Multiplier M) (x q : ℕ) : ℕ × ℕ × ℕ :=
  let N := bits q
  let K := bits x
  let r := recip m (N+K) (q * 2^K)
  let u := m.mul x r.1
  let y := u.1 / 2^(2*N+K)
  let v := m.mul y q
  let w := adc (K+1) x (2^(K+1) - 1 - v.1) 1
  let z := adc (N+1) (w.1 % 2^(K+1)) (2^(N+1) - 1 - q) 1
  if 2^(N+1) ≤ z.1 then
    let i := adc (K+1) y 0 1
    (i.1, z.1 % 2^(N+1), r.2 + u.2 + v.2 + w.2 + z.2 + i.2)
  else (y, w.1 % 2^(K+1), r.2 + u.2 + v.2 + w.2 + z.2)

/-- The charge of `divmod` on operands of total length `S`. -/
def rate (M : ℕ → ℕ) (S : ℕ) := M (36 * S) + 144 * S

theorem divmod_spec (hM : Rate M) (m : Multiplier M) (x q : ℕ) (hq : 0 < q) :
    (divmod m x q).1 = x / q ∧ (divmod m x q).2.1 = x % q ∧
      (divmod m x q).2.2 ≤ rate M (bits x + bits q) := by
  obtain ⟨hN1, hN⟩ := bits_lo hq
  have hqN := lt_two_pow q
  have hxK := lt_two_pow x
  unfold divmod
  set N := bits q with hNdef
  set K := bits x with hKdef
  have hK0 : 0 < 2^K := by positivity
  have ha₁ : 2^(N+K) ≤ 2 * (q * 2^K) := by rw [pow_add]; nlinarith
  have ha₂ : q * 2^K < 2^(N+K) := by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right hqN hK0
  obtain ⟨r₁, r₂⟩ := recip_spec hM m (N+K) (q * 2^K) ha₁ ha₂
  set Z := 2^(2*N+K) with hZ
  have h4 : 4^(N+K) = Z * 2^K := by
    rw [hZ, ← pow_add, show (4:ℕ) = 2^2 by norm_num, ← pow_mul]
    congr 1
    ring
  have hρ : 4^(N+K) / (q * 2^K) = Z / q := by rw [h4]; exact Nat.mul_div_mul_right Z q hK0
  rw [hρ] at r₁
  set ρ := Z / q with hρdef
  have hxZ : x < Z := hxK.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨y₁, y₂⟩ := approx hq hxZ
  have hρZ : q * ρ ≤ Z := Nat.mul_div_le Z q
  obtain ⟨u₁, u₂⟩ := m.mul_spec x (recip m (N+K) (q * 2^K)).1
  rw [r₁] at u₁ u₂
  simp only [r₁, u₁]
  set y := x * ρ / Z with hydef
  obtain ⟨v₁, v₂⟩ := m.mul_spec y q
  simp only [v₁]
  have hK1 : 2^(K+1) = 2 * 2^K := by rw [pow_succ]; ring
  have hN1' : 2^(N+1) = 2 * 2^N := by rw [pow_succ]; ring
  have hw := adc_spec (K+1) x (2^(K+1) - 1 - y * q) 1 (by omega) (by omega) (by decide)
  have hwm : (x + (2^(K+1) - 1 - y * q) + 1) % 2^(K+1) = x - y * q := by
    rw [show x + (2^(K+1) - 1 - y * q) + 1 = x - y * q + 2^(K+1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp only [hw, hwm]
  have hR : x - y * q < 2 * q := by
    have : (y + 2) * q = y * q + 2 * q := by ring
    omega
  have hz := adc_spec (N+1) (x - y * q) (2^(N+1) - 1 - q) 1 (by omega) (by omega) (by decide)
  simp only [hz]
  -- bit lengths and charges
  have hyx : y ≤ x := by
    rcases Nat.eq_zero_or_pos y with h | h
    · omega
    · calc y = y * 1 := (mul_one y).symm
        _ ≤ y * q := Nat.mul_le_mul_left y hq
        _ ≤ x := y₁
  have bρ : bits ρ ≤ N + K + 2 := by
    apply bits_le
    have : 2^N * ρ ≤ 2^N * 2^(N+K+1) := by
      calc 2^N * ρ ≤ 2 * (q * ρ) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right ρ hN
        _ ≤ 2 * Z := Nat.mul_le_mul_left 2 hρZ
        _ = 2^N * 2^(N+K+1) := by rw [hZ, ← pow_succ', ← pow_add]; congr 1; ring
    have := Nat.le_of_mul_le_mul_left this (by positivity)
    rw [pow_succ]
    have : 0 < 2^(N+K+1) := by positivity
    omega
  have by' : bits y ≤ K := (bits_mono hyx).trans le_rfl
  have hM₁ : M (32 * (N+K)) + M (bits x + bits ρ) + M (bits y + bits q) ≤ M (36 * (K + N)) := by
    have := hM.super (32 * (N+K)) (bits x + bits ρ)
    have := hM.super (32 * (N+K) + (bits x + bits ρ)) (bits y + bits q)
    have := hM.mono (show 32 * (N+K) + (bits x + bits ρ) + (bits y + bits q) ≤ 36 * (K + N) by
      omega)
    omega
  unfold rate
  by_cases hc : q ≤ x - y * q
  · have hc' : 2^(N+1) ≤ x - y * q + (2^(N+1) - 1 - q) + 1 := by omega
    have hi := adc_spec (K+1) y 0 1 (by omega) (by positivity) (by decide)
    simp only [hc', ite_true, hi]
    have hmod : (x - y * q + (2^(N+1) - 1 - q) + 1) % 2^(N+1) = x - y * q - q := by
      rw [show x - y * q + (2^(N+1) - 1 - q) + 1 = x - y * q - q + 2^(N+1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hdm : x / q = y + 1 ∧ x % q = x - y * q - q := by
      refine (Nat.div_mod_unique hq).mpr ⟨?_, by omega⟩
      have : q * (y + 1) = y * q + q := by ring
      omega
    refine ⟨by rw [hdm.1], hdm.2.symm, ?_⟩
    omega
  · have hc' : ¬ 2^(N+1) ≤ x - y * q + (2^(N+1) - 1 - q) + 1 := by omega
    simp only [hc', ite_false]
    have hdm : x / q = y ∧ x % q = x - y * q := by
      refine (Nat.div_mod_unique hq).mpr ⟨?_, by omega⟩
      have : q * y = y * q := by ring
      omega
    refine ⟨hdm.1.symm, hdm.2.symm, ?_⟩
    omega

theorem rate_spec (hM : Rate M) : Rate (rate M) where
  mono a b h := Nat.add_le_add (hM.mono (by omega)) (by omega)
  super a b := by
    unfold rate
    have := hM.super (36*a) (36*b)
    rw [← mul_add] at this
    omega

theorem le_rate (hM : Rate M) (S : ℕ) : M S ≤ rate M S :=
  (hM.mono (by omega)).trans (Nat.le_add_right _ _)

/-- Newton division as a `Batch.Divider` at the rate `rate M`. -/
def divider (m : Multiplier M) (hM : Rate M) : Divider (rate M) :=
  ⟨fun x q => ((divmod m x q).2.1, (divmod m x q).2.2),
    fun x q hq => ⟨(divmod_spec hM m x q hq).2.1, (divmod_spec hM m x q hq).2.2⟩⟩

end Newton

end DyadicRank
