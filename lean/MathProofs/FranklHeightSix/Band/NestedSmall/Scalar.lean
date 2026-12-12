import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nested exceptional members: scalar arithmetic (`Band/NestedSmall.lean`)

Pure natural-number arithmetic inequalities supporting `Band/NestedSmall.lean`:
* attached smaller complement (`b ≥ 5` and `b ∈ {3, 4}` for all `n ≥ 13`, `k ∈ {3, 4}`);
* atomic smaller complement (`n ≥ 512`, `k ∈ {3, 4}`): the `d` ceiling `12 d + 24 ≤ R`,
  the shared `U, V > 2r/3` finisher, and the subcases `b ≥ 5`, `b = 3` and `b = 4`.
-/

namespace FranklHeightSix

theorem nested_attached_five_arith {n b k : ℕ} (h13 : 13 ≤ n) (hb : 5 ≤ b)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (hinc : (b - 2) * (2 * n + b + 2 * k - 6) ≤ b * (n + 2 + k)) : False := by
  set c := b - 5
  have hb_eq : b = c + 5 := by omega
  have hb2 : b - 2 = c + 3 := by omega
  have hterm : 2 * n + b + 2 * k - 6 = 2 * n + c + (2 * k - 1) := by omega
  rw [hb2, hterm, hb_eq] at hinc
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith

theorem nested_attached_small_arith {n b q R W PB pL : ℕ} (h13 : 13 ≤ n)
    (hb3 : 3 ≤ b) (hb4 : b ≤ 4) (hq1 : 1 ≤ q) (hq4 : q ≤ 4)
    (hR : R = n + 1 ∨ R = n + 2) (hV : 12 * n + 4 ≤ 3 * W)
    (hW : R * W + 2 * PB ≤ b * PB + q * pL + R * R * 2 + R * (2 * b + q))
    (hPB : 4 * PB ≤ (n + q - b) ^ 2) (hpL : 4 * pL ≤ (n - b - q) ^ 2) : False := by
  have h1 : R * (12 * n + 4) ≤ 3 * ((b - 2) * PB + q * pL + 2 * (R * R) + R * (2 * b + q)) := by
    have hm := Nat.mul_le_mul_left R hV
    have hW' : R * W ≤ (b - 2) * PB + q * pL + 2 * (R * R) + R * (2 * b + q) := by
      have : b * PB = (b - 2) * PB + 2 * PB := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    nlinarith
  have hRle : R ≤ n + 2 := by omega
  have hRge : n + 1 ≤ R := by omega
  rcases (show b = 3 ∨ b = 4 by omega) with rfl | rfl
  · have hPB' : 4 * PB ≤ (n + 1) ^ 2 := hPB.trans (Nat.pow_le_pow_left (by omega) 2)
    have hpL' : 4 * pL ≤ (n - 4) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    set t := n - 4
    have ht : n = t + 4 := by omega
    have hqL : q * pL ≤ t ^ 2 := by nlinarith [hpL', hq4]
    rcases hR with rfl | rfl <;> nlinarith [h1, hPB', hqL, h13, hq4, ht]
  · have hPB' : 4 * PB ≤ n ^ 2 := hPB.trans (Nat.pow_le_pow_left (by omega) 2)
    have hpL' : 4 * pL ≤ (n - 5) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    set t := n - 5
    have ht : n = t + 5 := by omega
    have hqL : q * pL ≤ t ^ 2 := by nlinarith [hpL', hq4]
    rcases hR with rfl | rfl <;> nlinarith [h1, hPB', hqL, h13, hq4, ht]

theorem nested_atomic_d_ub {R d : ℕ} (hR : 513 ≤ R) (hsq : (d - 1) ^ 2 ≤ 3 * R + 4) :
    12 * d + 24 ≤ R := by
  by_contra hgt
  have h1 : R - 36 < 12 * (d - 1) := by omega
  have h2 : (R - 36) ^ 2 < (12 * (d - 1)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : (12 * (d - 1)) ^ 2 = 144 * (d - 1) ^ 2 := by ring
  set t := R - 513
  have hRt : R = t + 513 := by omega
  have hRsub : R - 36 = t + 477 := by omega
  rw [hRsub] at h2
  rw [hRt] at hsq
  nlinarith

theorem nested_atomic_finish_two_arith {n k R r d U V u v Ffull WL : ℕ}
    (h512 : 512 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hd : 12 * d + 24 ≤ R) (hU : 2 * r < 3 * U) (hV : 2 * r < 3 * V)
    (hqf : 2 * Ffull + (U + V) ≤ 2 * r + (u + v)) (huv : u + v + 4 ≤ n)
    (hlow : 4 * (n + 1 - d) ≤ WL + 2 * Ffull) (hWL : WL ≤ 2 * R) : False := by
  have hd_le : d ≤ n + 1 := by omega
  omega

theorem nested_atomic_b5_arith {n k R r b d U : ℕ}
    (h512 : 512 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb5 : 5 ≤ b) (hd : 12 * d + 24 ≤ R) (hUle : U ≤ r)
    (hinc : (b - 1) * (r - U + (n + 1 - d)) ≤ b * r) : 2 * r < 3 * U := by
  by_contra hle
  have hsub1 : r - U + (n + 1 - d) = r + n + 1 - U - d := by omega
  have h1 : 4 * (r - U + (n + 1 - d)) + (b - 5) * (r - U + (n + 1 - d)) ≤
      4 * r + (b - 5) * r + r := by
    have : b - 1 = 4 + (b - 5) := by omega
    have : b = 4 + (b - 5) + 1 := by omega
    nlinarith
  have h2 : r ≤ r - U + (n + 1 - d) := by omega
  have h3 : (b - 5) * r ≤ (b - 5) * (r - U + (n + 1 - d)) := Nat.mul_le_mul_left _ h2
  omega

theorem nested_atomic_b3_q3_arith {n k R q W PB pL : ℕ}
    (h512 : 512 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k)
    (hq1 : 1 ≤ q) (hq3 : q ≤ 3) (hV : 12 * n + 4 ≤ 3 * W)
    (hW : R * W + 2 * PB ≤ 3 * PB + q * pL + R * R * 2 + R * (6 + q))
    (hPB : PB ≤ R * R) (hpL : 4 * pL ≤ (n - 3 - q) ^ 2) : False := by
  have h1 : (n - 3 - q) ^ 2 ≤ R * R := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have h2 : 4 * (q * pL) ≤ 3 * (R * R) := by nlinarith [h1, hpL, hq3]
  have hR1 : R ≤ n + 2 := by omega
  nlinarith [hV, hW, hPB, h2, hR1, h512, hq3]

theorem nested_atomic_b3_q4_arith {n k R r W U V pL : ℕ}
    (h512 : 512 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hV : 12 * n + 4 ≤ 3 * W)
    (hW : R * W + 2 * (U * V) ≤ 3 * (U * V) + 4 * pL + R * R * 2 + R * 10)
    (hpL : 4 * pL ≤ (n - 7) ^ 2) (hU : U ≤ R) (hVle : V ≤ R) :
    2 * r < 3 * U ∧ 2 * r < 3 * V := by
  have h1 : (n - 7) ^ 2 ≤ R * R := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hPB : 2 * r * R < 3 * (U * V) := by
    have hR1 : R ≤ n + 2 := by omega
    have hr1 : r = R + 1 := by omega
    nlinarith [hV, hW, hpL, h1, hR1, hr1, h512]
  exact ⟨by nlinarith [Nat.mul_le_mul_left U hVle], by nlinarith [Nat.mul_le_mul_right V hU]⟩

theorem nested_atomic_b4_sum_arith {n k R r d U V : ℕ}
    (h512 : 512 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hd : 12 * d + 24 ≤ R) (hU : U ≤ r) (hV : V ≤ r)
    (hinc : 3 * (r - U + (r - V) + (n + 1 - d)) ≤ 4 * (n + 2 + k)) :
    4 * r < 3 * (U + V) := by
  omega

theorem nested_atomic_b4_finish_arith {n k R r q d U V u v Ffull W WL pL : ℕ}
    (h512 : 512 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hd : 12 * d + 24 ≤ R) (hU : U ≤ r) (hV : V ≤ r)
    (hinc : 3 * (r - U + (r - V) + (n + 1 - d)) ≤ 4 * (n + 2 + k))
    (hVau : 12 * n + 4 ≤ 3 * W)
    (hW : R * W + 2 * (U * V) ≤ 4 * (U * V) + q * pL + R * R * 2 + R * (8 + q))
    (hpL : 4 * pL ≤ (n - 4 - q) ^ 2)
    (hWL : R * WL + 2 * (U * V) ≤ 2 * (R * R))
    (hqf : 2 * Ffull + (U + V) ≤ 2 * r + (u + v)) (huv : u + v + (4 + q) ≤ n)
    (hlow : 3 * (n + 1 - d) ≤ WL + 2 * Ffull) : False := by
  have hqp : q * pL ≤ R * R := by
    have h1 : (n - 4 - q) ^ 2 ≤ R * R := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    nlinarith [h1, hpL, hq4]
  have h2PB : R * (3 * n - 50) ≤ 6 * (U * V) := by
    have hR1 : R ≤ n + 2 := by omega
    have hsub : (3 * n - 50) + 9 * R + 36 ≤ 12 * n + 4 := by omega
    have hm1 := Nat.mul_le_mul_left R hsub
    have hm2 := Nat.mul_le_mul_left R hVau
    nlinarith [hm1, hm2, hW, hqp, hq4]
  have hWL_ub : 3 * WL + (3 * n - 50) ≤ 6 * R := by
    have hmul : R * (3 * WL + (3 * n - 50)) ≤ R * (6 * R) := by
      nlinarith [hWL, h2PB]
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  omega

end FranklHeightSix
