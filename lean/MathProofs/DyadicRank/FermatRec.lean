import MathProofs.DyadicRank.FermatMul
import MathProofs.DyadicRank.RemainderTree

/-! The whole recursion for products modulo `2^(2^k)+1`, with the full-adder
count of `Bits`. Below level four, and when the budget of levels is spent, the
schoolbook routine `Bits.times` is used. The word `2^(2^k)` is `-1`, so its
products are negations. From level four on, `step` splits the words and calls
the recursion at level `inner k`. With a budget of `k` levels the cells stay
below `600 (k+1)^2 2^k`. For operands below `2^N`, level `⌈log₂ N⌉ + 1` holds
the whole product, so the recursion multiplies integers within
`2400 N (⌈log₂ N⌉ + 2)^2` cells. That charge is a `Batch.Rate`. -/
namespace DyadicRank.Fermat
open Bits

/-- Schoolbook multiplication modulo `2^(2^k)+1`. -/
def base (k x y : ℕ) : ℕ × ℕ := times (2^k+1) (2^(2^k)+1) x (2^k+1) y

theorem base_spec (k : ℕ) (x y : ZMod (2^(2^k)+1)) :
    base k x.val y.val = ((x*y).val, 4 * (2^k+2) * (2^k+1)) := by
  rw [base, times_spec (2^k+1) (fermat_le (2^k)) x y]

/-- Products modulo `2^(2^k)+1` with a budget of `n` levels. Testing a word
for `2^(2^k)` reads its top bit, a word selection outside the count. -/
def mulAt : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, k, x, y => base k x y
  | n+1, k, x, y =>
    if 4 ≤ k then
      if x = 2^(2^k) then minus (2^k+1) (2^(2^k)+1) 0 y
      else if y = 2^(2^k) then minus (2^k+1) (2^(2^k)+1) 0 x
      else step k (mulAt n (inner k)) x y
    else base k x y

/-- The cell bound of `mulAt`, by the same recursion. -/
def cellsAt : ℕ → ℕ → ℕ
  | 0, k => 4 * (2^k+2) * (2^k+1)
  | n+1, k => if 4 ≤ k then 2^(half k) * cellsAt n (inner k) + over k else 4 * (2^k+2) * (2^k+1)

theorem neg_one_of_val (k : ℕ) (x : ZMod (2^(2^k)+1)) (h : x.val = 2^(2^k)) : x = -1 := by
  rw [← ZMod.natCast_zmod_val x, h]
  push_cast
  exact two_pow_eq (2^k)

/-- A negation costs less than the rest of a level. -/
theorem negate_le {k : ℕ} : 2 * (2^k+1+1) ≤ over k := by
  unfold over
  omega

theorem mulAt_spec : ∀ (n k : ℕ) (x y : ZMod (2^(2^k)+1)),
    (mulAt n k x.val y.val).1 = (x*y).val ∧ (mulAt n k x.val y.val).2 ≤ cellsAt n k
  | 0, k, x, y => by
    rw [mulAt, cellsAt, base_spec]
    exact ⟨rfl, le_rfl⟩
  | n+1, k, x, y => by
    rw [mulAt, cellsAt]
    by_cases hk : 4 ≤ k
    · rw [ite_eq_left hk, ite_eq_left hk]
      have hneg : ∀ z : ZMod (2^(2^k)+1), minus (2^k+1) (2^(2^k)+1) 0 z.val =
          ((0 - z).val, 2 * (2^k+1+1)) := by
        intro z
        have h := minus_spec (2^k+1) (fermat_le (2^k)) (0 : ZMod (2^(2^k)+1)) z
        rwa [ZMod.val_zero] at h
      have hm : 2 * (2^k+1+1) ≤ 2^(half k) * cellsAt n (inner k) + over k :=
        negate_le.trans (Nat.le_add_left _ _)
      by_cases hx : x.val = 2^(2^k)
      · rw [ite_eq_left hx, hneg, neg_one_of_val k x hx]
        exact ⟨by rw [zero_sub, neg_one_mul], hm⟩
      · rw [ite_eq_right hx]
        by_cases hy : y.val = 2^(2^k)
        · rw [ite_eq_left hy, hneg, neg_one_of_val k y hy]
          exact ⟨by rw [zero_sub, mul_neg_one], hm⟩
        · rw [ite_eq_right hy]
          have hx' := x.val_lt
          have hy' := y.val_lt
          obtain ⟨h₁, h₂⟩ := step_value hk (mulAt n (inner k)) (cellsAt n (inner k))
            (fun u v => mulAt_spec n (inner k) u v) x.val y.val (by omega) (by omega)
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h₁
          exact ⟨h₁, h₂⟩
    · rw [ite_eq_right hk, ite_eq_right hk, base_spec]
      exact ⟨rfl, le_rfl⟩

/-- The cells of one level besides the pointwise products, per bit of the word. -/
theorem over_le {k : ℕ} (hk : 4 ≤ k) : over k ≤ 30 * (k * 2^k) + 149 * 2^k := by
  have h₁ := pieces_wid hk
  have h₂ := pieces_le hk
  have h₃ := wid_le hk
  have h₄ : 2 * half k ≤ k + 2 := by unfold half; omega
  have h₅ : 2^4 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  rw [pow_succ] at h₂
  have e₁ : 2^(half k) * (wid k + 2) ≤ 5 * 2^k := by rw [mul_add]; omega
  have e₂ : half k * 2^(half k) * (wid k + 2) ≤ 5 * (half k * 2^k) := by
    rw [mul_assoc]
    calc half k * (2^(half k) * (wid k + 2)) ≤ half k * (5 * 2^k) := Nat.mul_le_mul_left _ e₁
      _ = 5 * (half k * 2^k) := by ring
  have e₃ : 2 * (half k * 2^k) ≤ k * 2^k + 2 * 2^k := by
    rw [← mul_assoc, ← add_mul]
    exact Nat.mul_le_mul_right _ h₄
  unfold over
  omega

theorem cellsAt_four (n : ℕ) : cellsAt (n+1) 4 = 7132 := by
  have h : cellsAt n 3 = 360 := by cases n <;> rfl
  rw [cellsAt, ite_eq_left (le_refl 4), show inner 4 = 3 from rfl, h]
  rfl

/-- With `v` levels above level three, the cells are below `600 v^2 2^(v+3)`. -/
theorem cellsAt_le : ∀ (n v : ℕ), 1 ≤ v → v + 3 ≤ n →
    cellsAt n (v+3) + 2^(v+3) * (30 * v + 100) ≤ 600 * (v^2 * 2^(v+3))
  | 0, _, _, h => absurd h (by omega)
  | n+1, v, hv, hn => by
    rcases Nat.eq_or_lt_of_le hv with rfl | hv2
    · rw [cellsAt_four]
      decide
    have hk : 4 ≤ v + 3 := by omega
    obtain ⟨v', hin⟩ : ∃ v', inner (v+3) = v' + 3 := ⟨inner (v+3) - 3, by unfold inner half; omega⟩
    have hv' : 1 ≤ v' := by unfold inner half at hin; omega
    have hlo : 2 * v' ≤ v := by unfold inner half at hin; omega
    have hhi : v ≤ 2 * v' + 1 := by unfold inner half at hin; omega
    have hn' : v' + 3 ≤ n := by have := inner_lt hk; omega
    have ih := cellsAt_le n v' hv' hn'
    rw [cellsAt, ite_eq_left hk, hin]
    have hpw : 2^(half (v+3)) * 2^(v'+3) = 4 * 2^(v+3) := by
      rw [← pow_add, ← hin, half_add_inner hk, pow_add]
      ring
    have ha : 2^(half (v+3)) * cellsAt n (v'+3) + 120 * (v' * 2^(v+3)) + 400 * 2^(v+3) ≤
        2400 * (v'^2 * 2^(v+3)) := by
      have := Nat.mul_le_mul_left (2^(half (v+3))) ih
      have e₁ : 2^(half (v+3)) * (cellsAt n (v'+3) + 2^(v'+3) * (30 * v' + 100)) =
          2^(half (v+3)) * cellsAt n (v'+3) + 120 * (v' * 2^(v+3)) + 400 * 2^(v+3) := by
        rw [mul_add, ← mul_assoc, hpw]
        ring
      have e₂ : 2^(half (v+3)) * (600 * (v'^2 * 2^(v'+3))) = 2400 * (v'^2 * 2^(v+3)) := by
        rw [show 2^(half (v+3)) * (600 * (v'^2 * 2^(v'+3))) =
          600 * (v'^2 * (2^(half (v+3)) * 2^(v'+3))) by ring, hpw]
        ring
      rwa [e₁, e₂] at this
    have hb : over (v+3) ≤ 30 * (v * 2^(v+3)) + 239 * 2^(v+3) := by
      have := over_le hk
      rw [add_mul] at this
      omega
    have hc : 4 * (v'^2 * 2^(v+3)) ≤ v^2 * 2^(v+3) := by
      rw [← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      have := Nat.pow_le_pow_left hlo 2
      rw [mul_pow] at this
      omega
    have hd : v * 2^(v+3) ≤ 2 * (v' * 2^(v+3)) + 2^(v+3) := by
      have := Nat.mul_le_mul_right (2^(v+3)) hhi
      rw [add_mul, mul_assoc, one_mul] at this
      exact this
    rw [show 2^(v+3) * (30 * v + 100) = 30 * (v * 2^(v+3)) + 100 * 2^(v+3) by ring]
    omega

/-- Products modulo `2^(2^k)+1` with a budget of `k` levels. -/
def mulMod (k x y : ℕ) := mulAt k k x y

/-- With a budget of `k` levels the cells stay below `600 (k+1)^2 2^k`. -/
theorem cellsMod_le (k : ℕ) : cellsAt k k ≤ 600 * (k+1)^2 * 2^k := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k <;> decide
  · obtain ⟨v, rfl⟩ : ∃ v, k = v + 3 := ⟨k - 3, by omega⟩
    have := cellsAt_le (v+3) v (by omega) le_rfl
    have hv : v^2 ≤ (v+3+1)^2 := Nat.pow_le_pow_left (by omega) 2
    have := Nat.mul_le_mul_right (2^(v+3)) hv
    nlinarith

theorem mulMod_spec (k : ℕ) (x y : ZMod (2^(2^k)+1)) :
    (mulMod k x.val y.val).1 = (x*y).val ∧ (mulMod k x.val y.val).2 ≤ 600 * (k+1)^2 * 2^k := by
  obtain ⟨h₁, h₂⟩ := mulAt_spec k k x y
  exact ⟨h₁, h₂.trans (cellsMod_le k)⟩

/-- The charge of `natMul` on `N`-bit operands. -/
def rate (N : ℕ) := 2400 * N * (Nat.clog 2 N + 2)^2

theorem rate_spec : Batch.Rate rate where
  mono a b h := by
    unfold rate
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.clog_mono_right 2 h) 2) 2)
  super a b := by
    unfold rate
    have ha : (Nat.clog 2 a + 2)^2 ≤ (Nat.clog 2 (a+b) + 2)^2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.le_add_right a b)) 2) 2
    have hb : (Nat.clog 2 b + 2)^2 ≤ (Nat.clog 2 (a+b) + 2)^2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.le_add_left b a)) 2) 2
    calc 2400 * a * (Nat.clog 2 a + 2)^2 + 2400 * b * (Nat.clog 2 b + 2)^2
        ≤ 2400 * a * (Nat.clog 2 (a+b) + 2)^2 + 2400 * b * (Nat.clog 2 (a+b) + 2)^2 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb)
      _ = 2400 * (a+b) * (Nat.clog 2 (a+b) + 2)^2 := by ring

/-- Integer products of operands below `2^N`, at level `⌈log₂ N⌉ + 1`. -/
def natMul (N x y : ℕ) : ℕ × ℕ := if N = 0 then (0, 0) else mulMod (Nat.clog 2 N + 1) x y

theorem two_pow_clog_lt {N : ℕ} (hN : 1 ≤ N) : 2^(Nat.clog 2 N) < 2 * N := by
  rcases Nat.eq_or_lt_of_le hN with rfl | h
  · rw [Nat.clog_one_right]
    norm_num
  · have h₁ := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have h₂ := Nat.clog_pos (by decide : 1 < 2) h
    rw [← Nat.succ_pred_eq_of_pos h₂, pow_succ]
    omega

theorem natMul_spec (N x y : ℕ) (hx : x < 2^N) (hy : y < 2^N) :
    (natMul N x y).1 = x * y ∧ (natMul N x y).2 ≤ rate N := by
  unfold natMul rate
  by_cases hN : N = 0
  · subst hN
    rw [pow_zero] at hx hy
    rw [ite_eq_left rfl, show x = 0 by omega]
    exact ⟨by rw [zero_mul], Nat.zero_le _⟩
  rw [ite_eq_right hN]
  have hc : N ≤ 2^(Nat.clog 2 N) := Nat.le_pow_clog (by decide) N
  have hc' := two_pow_clog_lt (Nat.one_le_iff_ne_zero.mpr hN)
  generalize Nat.clog 2 N = c at hc hc' ⊢
  have hK : 2^(c+1) = 2 * 2^c := by rw [pow_succ]; ring
  have hle : 2^N ≤ 2^(2^(c+1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hxy : x * y < 2^(2^(c+1)) := by
    calc x * y < 2^N * 2^N := Nat.mul_lt_mul'' hx hy
      _ = 2^(2*N) := by rw [← pow_add, two_mul]
      _ ≤ 2^(2^(c+1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have ex : ((x : ZMod (2^(2^(c+1))+1))).val = x := ZMod.val_cast_of_lt (by omega)
  have ey : ((y : ZMod (2^(2^(c+1))+1))).val = y := ZMod.val_cast_of_lt (by omega)
  have exy : ((x * y : ℕ) : ZMod (2^(2^(c+1))+1)).val = x * y := ZMod.val_cast_of_lt (by omega)
  obtain ⟨h₁, h₂⟩ := mulMod_spec (c+1) (x : ZMod (2^(2^(c+1))+1)) (y : ZMod (2^(2^(c+1))+1))
  rw [ex, ey] at h₁ h₂
  rw [← Nat.cast_mul, exy] at h₁
  refine ⟨h₁, h₂.trans ?_⟩
  rw [hK, show c + 1 + 1 = c + 2 by ring]
  have : 2 * 2^c ≤ 4 * N := by omega
  calc 600 * (c+2)^2 * (2 * 2^c) ≤ 600 * (c+2)^2 * (4 * N) := Nat.mul_le_mul_left _ this
    _ = 2400 * N * (c+2)^2 := by ring

/-- The recursion as a multiplication routine at its rate. -/
def multiplier : Batch.Multiplier rate := ⟨natMul, natMul_spec⟩

end DyadicRank.Fermat
