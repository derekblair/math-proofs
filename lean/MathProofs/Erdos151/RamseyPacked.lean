import MathProofs.Erdos151.RamseyClassRows
import Mathlib.Tactic.LinearCombination

/-! Digits of packed numbers. A list of positions with digits packs into one
number: the digit of a position is at its place in base `b`. The digit of the
packed number at a listed position is the listed digit, and zero at a position
that is not listed, when the positions are distinct and the digits are below
the base (`Cnt.dig_packL_mem`, `Cnt.dig_packL_not`). The kernel reads a digit
with three arithmetic operations, where it unfolds a list for every step of a
membership test. -/
open Finset

namespace Erdos151

/-- The digit of a number at a position, in base `b`. -/
def Cnt.dig (b x k : ℕ) : ℕ := x / b ^ k % b

/-- The positions of a list of positions with digits. -/
def Cnt.keys (l : List (ℕ × ℕ)) : List ℕ := l.map Prod.fst

/-- The digits of a list are below the base. -/
def Cnt.digitsBelow (b : ℕ) (l : List (ℕ × ℕ)) : Prop := ∀ p ∈ l, p.2 < b

/-- The packed number of a list of positions with digits. -/
def Cnt.packL (b : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: l => p.2 * b ^ p.1 + Cnt.packL b l

theorem Cnt.dig_zero (b k : ℕ) : Cnt.dig b 0 k = 0 := by
  simp [Cnt.dig]

/-- The binary digit of a number is its bit: the kernel shifts and masks. -/
theorem Cnt.dig2_eq_testBit (m a : ℕ) : Nat.testBit m a = decide (Cnt.dig 2 m a = 1) := by
  have h : ∀ x : ℕ, 1 &&& x = x % 2 := by
    intro x
    simp
  unfold Cnt.dig Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, h]
  by_cases hh : m / 2 ^ a % 2 = 1
  · simp [hh]
  · have : m / 2 ^ a % 2 = 0 := by omega
    simp [this]

theorem Cnt.dig_mul_pow (b u k : ℕ) (hb : 0 < b) : Cnt.dig b (u * b ^ k) k = u % b := by
  unfold Cnt.dig
  rw [Nat.mul_comm, Nat.mul_div_cancel_left _ (Nat.pow_pos (n := k) hb)]

/-- The digit at a position of a packed digit and a rest: the digits add. -/
theorem Cnt.dig_add_pow (b u m k : ℕ) (hb : 0 < b) :
    Cnt.dig b (u * b ^ k + m) k = (u + Cnt.dig b m k) % b := by
  unfold Cnt.dig
  have h : (u * b ^ k + m) / b ^ k = u + m / b ^ k := by
    rw [Nat.add_comm (u * b ^ k) m, Nat.mul_comm u (b ^ k),
      Nat.add_mul_div_left _ _ (Nat.pow_pos (n := k) hb), Nat.add_comm]
  rw [h]
  simp only [Nat.add_mod, Nat.mod_mod]

/-- A packed digit leaves the digits above its position unchanged when the rest
has no digit there. -/
theorem Cnt.dig_add_pow_below (b u m : ℕ) {x a : ℕ} (hb : 0 < b) (hu : u < b)
    (hx : Cnt.dig b m x = 0) (hxa : x < a) : Cnt.dig b (u * b ^ x + m) a = Cnt.dig b m a := by
  have hc : 0 < b ^ x := Nat.pow_pos (n := x) hb
  obtain ⟨q, hq⟩ : ∃ q, m / b ^ x = b * q := ⟨m / b ^ x / b, by
    have h := hx
    unfold Cnt.dig at h
    have := Nat.div_add_mod (m / b ^ x) b
    omega⟩
  have hmr : m = b ^ x * (b * q) + m % b ^ x := by rw [← hq, Nat.div_add_mod]
  have hrlt : m % b ^ x < b ^ x := Nat.mod_lt _ hc
  have hpow : b ^ (x + 1) = b ^ x * b := by rw [Nat.pow_succ, Nat.mul_comm]
  have hsum : u * b ^ x + m = m % b ^ x + b ^ x * (u + b * q) := by
    linear_combination hmr
  have key : (u * b ^ x + m) / b ^ (x + 1) = m / b ^ (x + 1) := by
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsum,
      Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt hrlt, zero_add, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt hu, zero_add, hq, Nat.mul_div_cancel_left _ hb]
  unfold Cnt.dig
  have ha : b ^ a = b ^ (x + 1) * b ^ (a - x - 1) := by
    have hd : x + 1 + (a - x - 1) = a := by omega
    rw [← Nat.pow_add, hd]
  rw [ha, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, key]

/-- A packed digit leaves the digits below its position unchanged. -/
theorem Cnt.dig_add_pow_above (b u m : ℕ) {x a : ℕ} (hb : 0 < b) (hax : a < x) :
    Cnt.dig b (u * b ^ x + m) a = Cnt.dig b m a := by
  have hx : b ^ x = b ^ a * b ^ (x - a) := by
    rw [← Nat.pow_add, show a + (x - a) = x from by omega]
  unfold Cnt.dig
  have h : (u * b ^ x + m) / b ^ a = m / b ^ a + b ^ (x - a) * u := by
    rw [hx, show u * (b ^ a * b ^ (x - a)) + m = m + b ^ a * (b ^ (x - a) * u) by ring,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (n := a) hb)]
  rw [h, Nat.add_mod]
  have h2 : b ^ (x - a) * u % b = 0 := by
    refine Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left ?_ u)
    have hd : b ∣ b ^ (x - a) := by
      obtain ⟨d, hd⟩ : ∃ d, x - a = d + 1 := ⟨x - a - 1, by omega⟩
      rw [hd, Nat.pow_succ]
      exact dvd_mul_of_dvd_right (dvd_refl b) _
    exact hd
  rw [h2, Nat.add_zero, Nat.mod_mod]

/-- The digit of a packed list at a position that is not listed is zero. -/
theorem Cnt.dig_packL_not (b : ℕ) (hb : 0 < b) :
    ∀ (l : List (ℕ × ℕ)), (Cnt.keys l).Nodup → Cnt.digitsBelow b l →
      ∀ k, k ∉ Cnt.keys l → Cnt.dig b (Cnt.packL b l) k = 0 := by
  intro l
  induction l with
  | nil => intro _ _ k _; exact Cnt.dig_zero b k
  | cons q l ih =>
      intro hnd hd k hk
      have hk' : k ∉ q.1 :: Cnt.keys l := hk
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
      have hdl : Cnt.digitsBelow b l := fun r hr => hd r (List.mem_cons_of_mem _ hr)
      have hkq : k ≠ q.1 := fun e => hk' (by rw [e]; exact List.mem_cons_self ..)
      have hkl : k ∉ Cnt.keys l := fun m => hk' (List.mem_cons.mpr (Or.inr m))
      have hdq : q.2 < b := hd q (List.mem_cons_self ..)
      rw [Cnt.packL]
      by_cases hlt : q.1 < k
      · rw [Cnt.dig_add_pow_below (x := q.1) (a := k) b q.2 _ hb hdq (ih h2 hdl q.1 h1) hlt,
          ih h2 hdl k hkl]
      · rw [Cnt.dig_add_pow_above (x := q.1) (a := k) b q.2 _ hb (by omega), ih h2 hdl k hkl]

/-- The digit of a packed list at a listed position is the listed digit. -/
theorem Cnt.dig_packL_mem (b : ℕ) (hb : 0 < b) :
    ∀ (l : List (ℕ × ℕ)), (Cnt.keys l).Nodup → Cnt.digitsBelow b l →
      ∀ p ∈ l, Cnt.dig b (Cnt.packL b l) p.1 = p.2 := by
  intro l
  induction l with
  | nil => intro _ _ p hp; exact absurd hp List.not_mem_nil
  | cons q l ih =>
      intro hnd hd p hp
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
      have hdl : Cnt.digitsBelow b l := fun r hr => hd r (List.mem_cons_of_mem _ hr)
      have hdq : q.2 < b := hd q (List.mem_cons_self ..)
      have hzero : Cnt.dig b (Cnt.packL b l) q.1 = 0 := Cnt.dig_packL_not b hb l h2 hdl q.1 h1
      rcases List.mem_cons.mp hp with hp' | hp
      · rw [hp']
        rw [Cnt.packL, Cnt.dig_add_pow b q.2 _ q.1 hb, hzero, Nat.add_zero, Nat.mod_eq_of_lt hdq]
      · have hdig : Cnt.dig b (Cnt.packL b l) p.1 = p.2 := ih h2 hdl p hp
        have hne : q.1 ≠ p.1 := fun e => h1 (e ▸ List.mem_map_of_mem hp)
        rw [Cnt.packL]
        by_cases hlt : q.1 < p.1
        · rw [Cnt.dig_add_pow_below (x := q.1) (a := p.1) b q.2 _ hb hdq hzero hlt, hdig]
        · rw [Cnt.dig_add_pow_above (x := q.1) (a := p.1) b q.2 _ hb (by omega), hdig]

end Erdos151
