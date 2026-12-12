import MathProofs.FranklHeightSix.Band.Incomparable.OneAttachedScalar

/-!
# Complete nested atomic exclusion: scalar arithmetic (`n ≥ 13`)

Pure natural-number arithmetic refuting every nested atomic `TwoZero` configuration (`E' ⊂ E`,
`AtomicBlock F E`, `1 ≤ q ≤ 4`, `b ≥ 3`) for all `n ≥ 13` and `k ∈ {3, 4}`, with no finite check.
-/

namespace FranklHeightSix

/-- If `3(n + 1) ≤ W_out(B)`, the `W_out(B)` ceiling fails for all `n ≥ 13`, `k ∈ {3, 4}`,
`1 ≤ q ≤ 4`, `b ≥ 3`. -/
theorem nested_min_act_three_arith {n k R b q PB pL WB : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k)
    (hb3 : 3 ≤ b) (hq1 : 1 ≤ q) (hq4 : q ≤ 4)
    (hpL : 4 * pL ≤ (n - b - q) ^ 2)
    (hWB : R * WB + 2 * PB ≤ q * pL + R * R * 2 + q * R)
    (h3D : 3 * (n + 1) ≤ WB) : False := by
  have hm := Nat.mul_le_mul_left R h3D
  obtain ⟨t, ht⟩ : ∃ t, n = t + 13 := ⟨n - 13, by omega⟩
  rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl
  · have hp : 4 * pL ≤ (t + 9) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith only [hWB, hm, hp, ht, hR]
  · have hp : 4 * pL ≤ (t + 8) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith only [hWB, hm, hp, ht, hR]
  · have hp : 4 * pL ≤ (t + 7) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith only [hWB, hm, hp, ht, hR]
  · have hp : 4 * pL ≤ (t + 6) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith only [hWB, hm, hp, ht, hR]

/-- All 12 remaining `(q, gU, gV)` configurations with `b = 3` fail total mass alone (`n ≥ 13`). -/
theorem nested_b3_small_arith {n k R r q W U V pL : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hV : 12 * n + 4 ≤ 3 * W)
    (hW : R * W + 2 * (U * V) ≤ 3 * (U * V) + q * pL + R * R * 2 + R * (6 + q))
    (hpL : 4 * pL ≤ (n - 3 - q) ^ 2)
    (hprod : (q = 1 ∧ 15 * (U * V) ≤ 8 * (r * r)) ∨ (q = 2 ∧ 9 * (U * V) ≤ 4 * (r * r)) ∨
      (q = 3 ∧ 3 * (U * V) ≤ r * r) ∨ (q = 4 ∧ 4 * (U * V) ≤ r * r)) : False := by
  have hW' : R * (12 * n + 4) ≤ 3 * (U * V) + 3 * (q * pL) + 6 * (R * R) + 3 * R * (6 + q) := by
    have hm := Nat.mul_le_mul_left R hV
    nlinarith only [hm, hW]
  obtain ⟨t, ht⟩ : ∃ t, n = t + 13 := ⟨n - 13, by omega⟩
  rcases hprod with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · have hpl : 4 * pL ≤ (t + 9) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hW', hp, hpl, ht, hR, hr]
  · have hpl : 4 * pL ≤ (t + 8) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hW', hp, hpl, ht, hR, hr]
  · have hpl : 4 * pL ≤ (t + 7) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hW', hp, hpl, ht, hR, hr]
  · have hpl : 4 * pL ≤ (t + 6) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hW', hp, hpl, ht, hR, hr]

/-- All 12 remaining `(q, gU, gV)` configurations with `b = 4` fail either total mass or the
`6 U V`-eliminated combination of total mass and `3 W_out(B)` (`n ≥ 13`). -/
theorem nested_b4_small_arith {n k R r q W WB U V pL : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hq1 : 1 ≤ q) (hV : 12 * n + 4 ≤ 3 * W)
    (hW : R * W + 2 * (U * V) ≤ 4 * (U * V) + q * pL + R * R * 2 + R * (8 + q))
    (hWB : R * WB + 2 * (U * V) ≤ q * pL + R * R * 2 + q * R)
    (hpL : 4 * pL ≤ (n - 4 - q) ^ 2)
    (hcase : (q ≤ 3 ∧ 2 * (n + 1) ≤ WB) ∨ (q = 1 ∧ n + 6 ≤ WB) ∨
      (q = 1 ∧ 3 * (U * V) ≤ r * r) ∨ (q = 2 ∧ 3 * (U * V) ≤ r * r) ∨
      (q = 3 ∧ 4 * (U * V) ≤ r * r) ∨ (q = 4 ∧ 4 * (U * V) ≤ r * r)) : False := by
  have hW' : R * (12 * n + 4) ≤ 6 * (U * V) + 3 * (q * pL) + 6 * (R * R) + 3 * R * (8 + q) := by
    have hm := Nat.mul_le_mul_left R hV
    nlinarith only [hm, hW]
  have helim : 3 * (R * WB) + R * (12 * n + 4) ≤
      12 * (R * R) + 6 * (q * pL) + 3 * R * (8 + 2 * q) := by
    nlinarith only [hW', hWB]
  obtain ⟨t, ht⟩ : ∃ t, n = t + 13 := ⟨n - 13, by omega⟩
  rcases hcase with ⟨hq3, h2D⟩ | ⟨rfl, hn6⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · have hm := Nat.mul_le_mul_left R h2D
    rcases (show q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl
    · have hpl : 4 * pL ≤ (t + 8) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [helim, hm, hpl, ht, hR]
    · have hpl : 4 * pL ≤ (t + 7) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [helim, hm, hpl, ht, hR]
    · have hpl : 4 * pL ≤ (t + 6) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [helim, hm, hpl, ht, hR]
  · have hm := Nat.mul_le_mul_left R hn6
    have hpl : 4 * pL ≤ (t + 8) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [helim, hm, hpl, ht, hR]
  · have hpl : 4 * pL ≤ (t + 8) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hW', hp, hpl, ht, hR, hr]
  · have hpl : 4 * pL ≤ (t + 7) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hW', hp, hpl, ht, hR, hr]
  · have hpl : 4 * pL ≤ (t + 6) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hW', hp, hpl, ht, hR, hr]
  · have hpl : 4 * pL ≤ (t + 5) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hW', hp, hpl, ht, hR, hr]

/-! ### Subcases with `b ≥ 5` (`n ≥ 13`) -/

/-- `b ≥ 5`, `(gU, gV) = (0, 0)`, any `q ∈ {1, 2, 3, 4}`. -/
theorem nested_b5_00 {n k R r b q U V d pL WB : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb5 : 5 ≤ b) (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hU : U ≤ r) (hV : V ≤ r) (hd : d ≤ n + 1)
    (hpL : 4 * pL ≤ (n - b - q) ^ 2)
    (hWB : R * WB + 2 * (U * V) ≤ q * pL + R * R * 2 + q * R)
    (hinc : (b - 1) * (r - U + (r - V) + (n + 1 - d)) ≤ b * (n + 2 + k))
    (hsq : (d - 1) ^ 2 ≤ WB) (hU0 : 2 * U ≤ r) (hV0 : 2 * V ≤ r) : False := by
  have h4 := atomic_two_mono (m := 4) (by omega) (by omega) hinc
  have hWB' : 4 * (R * WB) ≤ 8 * (R * R) + q * (n - 5 - q) ^ 2 + 4 * q * R := by
    have hp0 : 4 * pL ≤ (n - 5 - q) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    have hp := Nat.mul_le_mul_left q hp0
    nlinarith only [hWB, hp]
  rcases (show n = 13 ∨ n = 14 ∨ n = 15 ∨ 16 ≤ n by omega) with rfl | rfl | rfl | h16
  · have hd6 : 6 ≤ d - 1 := by omega
    have h36 : 36 ≤ WB := le_trans (by nlinarith only [hd6]) hsq
    have hm := Nat.mul_le_mul_left R h36
    rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl <;>
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> norm_num at hWB' <;>
      nlinarith only [hWB', hm, hR]
  · have hd7 : 7 ≤ d - 1 := by omega
    have h49 : 49 ≤ WB := le_trans (by nlinarith only [hd7]) hsq
    have hm := Nat.mul_le_mul_left R h49
    rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl <;>
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> norm_num at hWB' <;>
      nlinarith only [hWB', hm, hR]
  · have hd7 : 7 ≤ d - 1 := by omega
    have h49 : 49 ≤ WB := le_trans (by nlinarith only [hd7]) hsq
    have hm := Nat.mul_le_mul_left R h49
    rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl <;>
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> norm_num at hWB' <;>
      nlinarith only [hWB', hm, hR]
  · obtain ⟨s, hs⟩ : ∃ s, n = s + 16 := ⟨n - 16, by omega⟩
    obtain ⟨a, ha⟩ : ∃ a, a + k + 14 = 3 * n := ⟨3 * n - k - 14, by omega⟩
    have hsq2 : a ^ 2 ≤ 16 * (d - 1) ^ 2 := by
      have := Nat.pow_le_pow_left (show a ≤ 4 * (d - 1) by omega) 2; linarith
    have hR17 : 17 ≤ R := by omega
    have h17 : 17 * a ^ 2 ≤ 16 * (R * WB) :=
      (Nat.mul_le_mul_right (a ^ 2) hR17).trans
        ((Nat.mul_le_mul_left R hsq2).trans (by
          have := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left R hsq); linarith))
    rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl
    · have hsub : n - 5 - 1 = s + 10 := by omega
      rw [hsub] at hWB'
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [hWB', h17, ha, hs, hR]
    · have hsub : n - 5 - 2 = s + 9 := by omega
      rw [hsub] at hWB'
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [hWB', h17, ha, hs, hR]
    · have hsub : n - 5 - 3 = s + 8 := by omega
      rw [hsub] at hWB'
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [hWB', h17, ha, hs, hR]
    · have hsub : n - 5 - 4 = s + 7 := by omega
      rw [hsub] at hWB'
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [hWB', h17, ha, hs, hR]

/-- Small-`n` helper (`n ∈ {13, 14, 15}`) for `nested_b5_10` with `q ∈ {1, 2}`. -/
theorem nested_b5_10_small {n k R r q U V d pL WB : ℕ}
    (hn : n = 13 ∨ n = 14 ∨ n = 15) (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (hR : R + 2 = n + k) (hr : r + 1 = n + k) (hq12 : q = 1 ∨ q = 2)
    (hU : U ≤ r) (hV : V ≤ r) (hd : d ≤ n + 1)
    (hpL : 4 * pL ≤ (n - 5 - q) ^ 2)
    (hWB : R * WB + 2 * (U * V) ≤ q * pL + R * R * 2 + q * R)
    (h4 : 4 * (r - U + (r - V) + (n + 1 - d)) ≤ 5 * (n + 2 + k))
    (h4v : 4 * (r - V + (n + 1 - d)) ≤ 5 * r)
    (hsq : (d - 1) ^ 2 + (n + 1 - d) ≤ WB)
    (hU1 : r < 2 * U ∧ 3 * U ≤ 2 * r) (hV0 : 2 * V ≤ r) : False := by
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 = d - 1 := ⟨_, rfl⟩
  have hWB' : 4 * (R * WB) + 8 * (U * V) ≤ 8 * (R * R) + q * (n - 5 - q) ^ 2 + 4 * q * R := by
    have hq := Nat.mul_le_mul_left q hpL; nlinarith only [hWB, hq]
  have hsq' : d1 ^ 2 + (n - d1) ≤ WB := by
    have h1 : n + 1 - d = n - d1 := by omega
    rw [← hd1, h1] at hsq; exact hsq
  have hm := Nat.mul_le_mul_left R hsq'
  rcases hn with rfl | rfl | rfl <;> rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
  · have hR' : R = 14 := by omega
    rw [hR'] at hWB' hm
    rcases (show d1 = 4 ∨ d1 = 5 ∨ 6 ≤ d1 by omega) with rfl | rfl | hd6
    · have hUV : 63 ≤ U * V := Nat.mul_le_mul (show 9 ≤ U by omega) (show 7 ≤ V by omega)
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hUV]
    · have hUV : 40 ≤ U * V := Nat.mul_le_mul (show 8 ≤ U by omega) (show 5 ≤ V by omega)
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hUV]
    · have hnd : 13 - d1 + d1 = 13 := by omega
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hd6, hnd]
  · have hR' : R = 15 := by omega
    rw [hR'] at hWB' hm
    rcases (show d1 = 4 ∨ d1 = 5 ∨ 6 ≤ d1 by omega) with rfl | rfl | hd6
    · have hUV : 80 ≤ U * V := Nat.mul_le_mul (show 10 ≤ U by omega) (show 8 ≤ V by omega)
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hUV]
    · have hUV : 45 ≤ U * V := Nat.mul_le_mul (show 9 ≤ U by omega) (show 5 ≤ V by omega)
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hUV]
    · have hnd : 13 - d1 + d1 = 13 := by omega
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hd6, hnd]
  · have hR' : R = 15 := by omega
    rw [hR'] at hWB' hm
    rcases (show d1 = 5 ∨ 6 ≤ d1 by omega) with rfl | hd6
    · have hUV : 45 ≤ U * V := Nat.mul_le_mul (show 9 ≤ U by omega) (show 5 ≤ V by omega)
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hUV]
    · have hnd : 14 - d1 + d1 = 14 := by omega
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hd6, hnd]
  · have hR' : R = 16 := by omega
    rw [hR'] at hWB' hm
    rcases (show d1 = 4 ∨ d1 = 5 ∨ 6 ≤ d1 by omega) with rfl | rfl | hd6
    · have hUV : 88 ≤ U * V := Nat.mul_le_mul (show 11 ≤ U by omega) (show 8 ≤ V by omega)
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hUV]
    · have hUV : 45 ≤ U * V := Nat.mul_le_mul (show 9 ≤ U by omega) (show 5 ≤ V by omega)
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hUV]
    · have hnd : 14 - d1 + d1 = 14 := by omega
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hd6, hnd]
  · have hR' : R = 16 := by omega
    rw [hR'] at hWB' hm
    rcases (show d1 = 5 ∨ 6 ≤ d1 by omega) with rfl | hd6
    · have hUV : 54 ≤ U * V := Nat.mul_le_mul (show 9 ≤ U by omega) (show 6 ≤ V by omega)
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hUV]
    · have hnd : 15 - d1 + d1 = 15 := by omega
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hd6, hnd]
  · have hR' : R = 17 := by omega
    rw [hR'] at hWB' hm
    rcases (show d1 = 4 ∨ d1 = 5 ∨ 6 ≤ d1 by omega) with rfl | rfl | hd6
    · have hUV : 108 ≤ U * V := Nat.mul_le_mul (show 12 ≤ U by omega) (show 9 ≤ V by omega)
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hUV]
    · have hUV : 60 ≤ U * V := Nat.mul_le_mul (show 10 ≤ U by omega) (show 6 ≤ V by omega)
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hUV]
    · have hnd : 15 - d1 + d1 = 15 := by omega
      rcases hq12 with rfl | rfl <;> norm_num at hWB' hm <;> nlinarith only [hWB', hm, hd6, hnd]

/-- `b ≥ 5`, `(gU, gV) = (1, 0)`, `q = 3` (moderate `d`). -/
theorem nested_b5_10_q3 {n k R r b U V d pL WB : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb5 : 5 ≤ b) (hV : V ≤ r) (hd : d ≤ n + 1) (hpL : 4 * pL ≤ (n - b - 3) ^ 2)
    (hWB : R * WB + 2 * (U * V) ≤ 3 * pL + R * R * 2 + 3 * R)
    (hcapV : (b - 1) * (r - V + (n + 1 - d)) ≤ b * r)
    (hsq : (d - 1) ^ 2 + (n + 1 - d) * 2 ≤ WB) (h3d : 3 * d + (n + 1 - d) * 2 ≤ WB)
    (hU1 : r < 2 * U) (hbig : ¬ 4 * (n + 1 - d) ≤ r) : False := by
  have h4v := atomic_two_mono (m := 4) (by omega) (by omega) hcapV
  have hpL' : 4 * pL ≤ (n - 5 - 3) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
  have hWB' : 4 * (R * WB) + 8 * (U * V) ≤ 8 * (R * R) + 3 * (n - 5 - 3) ^ 2 + 12 * R := by
    have hq := Nat.mul_le_mul_left 3 hpL'; nlinarith only [hWB, hq]
  obtain ⟨v0, hv0_def⟩ : ∃ v0, v0 = 4 * (n + 1 - d) - r := ⟨_, rfl⟩
  have h8UV : v0 * r ≤ 8 * (U * V) := by
    have h1 : v0 ≤ 4 * V := by omega
    have h2 : r ≤ 2 * U := by omega
    have := Nat.mul_le_mul h1 h2; linarith
  obtain ⟨t, ht⟩ : ∃ t, n = t + 13 := ⟨n - 13, by omega⟩
  have hsub : n - 5 - 3 = t + 5 := by omega
  rw [hsub] at hWB'
  by_cases hd4 : d ≤ 4
  · have hm3 := Nat.mul_le_mul_left R (show 2 * (n + 1) + d ≤ WB by omega)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · have hv0_eq : v0 + 4 * d = 3 * t + 41 := by omega
      nlinarith only [hWB', hm3, h8UV, hd4, hv0_eq, ht, hR, hr]
    · have hv0_eq : v0 + 4 * d = 3 * t + 40 := by omega
      nlinarith only [hWB', hm3, h8UV, hd4, hv0_eq, ht, hR, hr]
  · obtain ⟨d1, hd1_def⟩ : ∃ d1, d1 = d - 1 := ⟨_, rfl⟩
    obtain ⟨nd, hnd_def⟩ : ∃ nd, nd = n - d1 := ⟨_, rfl⟩
    obtain ⟨m, hm_eq⟩ : ∃ m, d1 = m + 4 := ⟨d1 - 4, by omega⟩
    have hlin : 16 + 8 * m ≤ d1 ^ 2 := by nlinarith only [hm_eq]
    have hsq' : d1 ^ 2 + 2 * nd ≤ WB := by
      have h1 : n + 1 - d = nd := by omega
      rw [← hd1_def, h1] at hsq; linarith
    have hmsq := Nat.mul_le_mul_left R (show 16 + 8 * m + 2 * nd ≤ WB by omega)
    have hcomb : 4 * (R * (16 + 8 * m + 2 * nd)) + v0 * r ≤
        8 * (R * R) + 3 * (t + 5) ^ 2 + 12 * R := by linarith only [hWB', hmsq, h8UV]
    have hnd_m : nd + m = t + 9 := by omega
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · have hv0_eq : v0 + 4 * m = 3 * t + 21 := by omega
      have hRt : R = t + 14 := by omega
      have hrt : r = t + 15 := by omega
      rw [hRt, hrt] at hcomb
      nlinarith only [hcomb, hv0_eq, hnd_m]
    · have hv0_eq : v0 + 4 * m = 3 * t + 20 := by omega
      have hRt : R = t + 15 := by omega
      have hrt : r = t + 16 := by omega
      rw [hRt, hrt] at hcomb
      nlinarith only [hcomb, hv0_eq, hnd_m]

/-- `b ≥ 5`, `(gU, gV) = (1, 0)`, `q ∈ {1, 2}`, `n ≥ 16` (moderate `d`). -/
theorem nested_b5_10_large {n k R r q U V d pL WB : ℕ}
    (h16 : 16 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hq12 : q = 1 ∨ q = 2) (hU : U ≤ r) (hV : V ≤ r) (hd : d ≤ n + 1)
    (hpL : 4 * pL ≤ (n - 5 - q) ^ 2)
    (hWB : R * WB + 2 * (U * V) ≤ q * pL + R * R * 2 + q * R)
    (h4 : 4 * (r - U + (r - V) + (n + 1 - d)) ≤ 5 * (n + 2 + k))
    (h4v : 4 * (r - V + (n + 1 - d)) ≤ 5 * r)
    (hsq1 : (d - 1) ^ 2 + (n + 1 - d) ≤ WB)
    (hU1 : r < 2 * U ∧ 3 * U ≤ 2 * r) (hV0 : 2 * V ≤ r) (hbig : ¬ 4 * (n + 1 - d) ≤ r) :
    False := by
  have hWB' : 4 * (R * WB) + 8 * (U * V) ≤ 8 * (R * R) + q * (n - 5 - q) ^ 2 + 4 * q * R := by
    have hq := Nat.mul_le_mul_left q hpL; nlinarith only [hWB, hq]
  obtain ⟨v0, hv0_def⟩ : ∃ v0, v0 = 4 * (n + 1 - d) - r := ⟨_, rfl⟩
  obtain ⟨d1, hd1_def⟩ : ∃ d1, d1 = d - 1 := ⟨_, rfl⟩
  obtain ⟨nd, hnd_def⟩ : ∃ nd, nd = n - d1 := ⟨_, rfl⟩
  have h8UV : v0 * r ≤ 8 * (U * V) := by
    have h1 : v0 ≤ 4 * V := by omega
    have h2 : r ≤ 2 * U := by omega
    have := Nat.mul_le_mul h1 h2; linarith
  obtain ⟨s, hs⟩ : ∃ s, n = s + 16 := ⟨n - 16, by omega⟩
  obtain ⟨a, ha_def⟩ : ∃ a, a = 7 * n - 5 * k - 40 := ⟨_, rfl⟩
  obtain ⟨m, hm_eq⟩ : ∃ m, 12 * d1 = a + m := ⟨12 * d1 - a, by omega⟩
  have h144 : a ^ 2 + 104 * m ≤ 144 * d1 ^ 2 := by
    have ha52 : 52 ≤ a := by omega
    nlinarith only [hm_eq, ha52]
  have hsq' : d1 ^ 2 + nd ≤ WB := by
    have h1 : n + 1 - d = nd := by omega
    rw [← hd1_def, h1] at hsq1; exact hsq1
  have hmR : R * (a ^ 2 + 104 * m + 144 * nd) ≤ 144 * (R * WB) := by
    have h1 := Nat.mul_le_mul_left R (show a ^ 2 + 104 * m + 144 * nd ≤
      144 * d1 ^ 2 + 144 * nd by omega)
    have h2 := Nat.mul_le_mul_left 144 (Nat.mul_le_mul_left R hsq')
    linarith only [h1, h2]
  have hR17 : 17 ≤ R := by omega
  have hRs2 : 17 * (49 * s ^ 2) ≤ R * (49 * s ^ 2) := Nat.mul_le_mul_right _ hR17
  rcases hq12 with rfl | rfl
  · have hsub : n - 5 - 1 = s + 10 := by omega
    rw [hsub] at hWB'
    have hcomb : 4 * R * (a ^ 2 + 104 * m + 144 * nd) + 144 * (v0 * r) ≤
        144 * (8 * (R * R) + (s + 10) ^ 2 + 4 * R) := by
      have h2 := Nat.mul_le_mul_left 144 hWB'
      have h3 := Nat.mul_le_mul_left 144 h8UV
      linarith [Nat.mul_le_mul_left 4 hmR, h2, h3]
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · have ha : a = 7 * s + 57 := by omega
      have hR_s : R = s + 17 := by omega
      have hr_s : r = s + 18 := by omega
      have hnd12 : 12 * nd + 7 * s + 57 + m = 12 * s + 192 := by omega
      have hv0_le : 3 * v0 + m = 2 * s + 81 := by omega
      have hmul3 : 12 * R * (a ^ 2 + 104 * m + 144 * nd) + 144 * (3 * v0) * r ≤
          432 * (8 * (R * R) + (s + 10) ^ 2 + 4 * R) := by linarith
      have ha_sq : a ^ 2 = 49 * s ^ 2 + (798 * s + 3249) := by nlinarith only [ha]
      have hlin : 12 * (17 * (49 * s ^ 2)) + 12 * (s + 17) * (798 * s + 3249 + 104 * m) +
          144 * (s + 17) * (12 * nd) + 144 * (3 * v0) * (s + 18) ≤
          432 * (8 * (s + 17) ^ 2 + (s + 10) ^ 2 + 4 * (s + 17)) := by
        rw [ha_sq] at hmul3
        have h12 := Nat.mul_le_mul_left 12 hRs2
        rw [hR_s, hr_s] at hmul3; rw [hR_s] at h12
        nlinarith only [hmul3, h12]
      nlinarith only [hlin, hv0_le, hnd12]
    · have ha : a = 7 * s + 52 := by omega
      have hR_s : R = s + 18 := by omega
      have hr_s : r = s + 19 := by omega
      have hnd12 : 12 * nd + 7 * s + 52 + m = 12 * s + 192 := by omega
      have hv0_le : 3 * v0 + m = 2 * s + 83 := by omega
      have hmul3 : 12 * R * (a ^ 2 + 104 * m + 144 * nd) + 144 * (3 * v0) * r ≤
          432 * (8 * (R * R) + (s + 10) ^ 2 + 4 * R) := by linarith
      have ha_sq : a ^ 2 = 49 * s ^ 2 + (728 * s + 2704) := by nlinarith only [ha]
      have hlin : 12 * (17 * (49 * s ^ 2)) + 12 * (s + 18) * (728 * s + 2704 + 104 * m) +
          144 * (s + 18) * (12 * nd) + 144 * (3 * v0) * (s + 19) ≤
          432 * (8 * (s + 18) ^ 2 + (s + 10) ^ 2 + 4 * (s + 18)) := by
        rw [ha_sq] at hmul3
        have h12 := Nat.mul_le_mul_left 12 hRs2
        rw [hR_s, hr_s] at hmul3; rw [hR_s] at h12
        nlinarith only [hmul3, h12]
      rcases (show s = 0 ∨ 1 ≤ s by omega) with rfl | hs1
      · have hm8 : 8 ≤ m := by omega
        nlinarith only [hlin, hv0_le, hnd12, hm8]
      · nlinarith only [hlin, hv0_le, hnd12, hs1]
  · have hsub : n - 5 - 2 = s + 9 := by omega
    rw [hsub] at hWB'
    have hcomb : 4 * R * (a ^ 2 + 104 * m + 144 * nd) + 144 * (v0 * r) ≤
        144 * (8 * (R * R) + 2 * (s + 9) ^ 2 + 8 * R) := by
      have h2 := Nat.mul_le_mul_left 144 hWB'
      have h3 := Nat.mul_le_mul_left 144 h8UV
      linarith [Nat.mul_le_mul_left 4 hmR, h2, h3]
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · have ha : a = 7 * s + 57 := by omega
      have hR_s : R = s + 17 := by omega
      have hr_s : r = s + 18 := by omega
      have hnd12 : 12 * nd + 7 * s + 57 + m = 12 * s + 192 := by omega
      have hv0_le : 3 * v0 + m = 2 * s + 81 := by omega
      have hmul3 : 12 * R * (a ^ 2 + 104 * m + 144 * nd) + 144 * (3 * v0) * r ≤
          432 * (8 * (R * R) + 2 * (s + 9) ^ 2 + 8 * R) := by linarith
      have ha_sq : a ^ 2 = 49 * s ^ 2 + (798 * s + 3249) := by nlinarith only [ha]
      have hlin : 12 * (17 * (49 * s ^ 2)) + 12 * (s + 17) * (798 * s + 3249 + 104 * m) +
          144 * (s + 17) * (12 * nd) + 144 * (3 * v0) * (s + 18) ≤
          432 * (8 * (s + 17) ^ 2 + 2 * (s + 9) ^ 2 + 8 * (s + 17)) := by
        rw [ha_sq] at hmul3
        have h12 := Nat.mul_le_mul_left 12 hRs2
        rw [hR_s, hr_s] at hmul3; rw [hR_s] at h12
        nlinarith only [hmul3, h12]
      nlinarith only [hlin, hv0_le, hnd12]
    · have ha : a = 7 * s + 52 := by omega
      have hR_s : R = s + 18 := by omega
      have hr_s : r = s + 19 := by omega
      have hnd12 : 12 * nd + 7 * s + 52 + m = 12 * s + 192 := by omega
      have hv0_le : 3 * v0 + m = 2 * s + 83 := by omega
      have hmul3 : 12 * R * (a ^ 2 + 104 * m + 144 * nd) + 144 * (3 * v0) * r ≤
          432 * (8 * (R * R) + 2 * (s + 9) ^ 2 + 8 * R) := by linarith
      have ha_sq : a ^ 2 = 49 * s ^ 2 + (728 * s + 2704) := by nlinarith only [ha]
      have hlin : 12 * (17 * (49 * s ^ 2)) + 12 * (s + 18) * (728 * s + 2704 + 104 * m) +
          144 * (s + 18) * (12 * nd) + 144 * (3 * v0) * (s + 19) ≤
          432 * (8 * (s + 18) ^ 2 + 2 * (s + 9) ^ 2 + 8 * (s + 18)) := by
        rw [ha_sq] at hmul3
        have h12 := Nat.mul_le_mul_left 12 hRs2
        rw [hR_s, hr_s] at hmul3; rw [hR_s] at h12
        nlinarith only [hmul3, h12]
      rcases (show s = 0 ∨ 1 ≤ s by omega) with rfl | hs1
      · have hm8 : 8 ≤ m := by omega
        nlinarith only [hlin, hv0_le, hnd12, hm8]
      · nlinarith only [hlin, hv0_le, hnd12, hs1]

/-- `b ≥ 5`, `(gU, gV) = (1, 0)`, `q ∈ {1, 2, 3}`. -/
theorem nested_b5_10 {n k R r b q U V d pL WB : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb5 : 5 ≤ b) (hq1 : 1 ≤ q) (hq3 : q ≤ 3) (hU : U ≤ r) (hV : V ≤ r) (hd : d ≤ n + 1)
    (hpL : 4 * pL ≤ (n - b - q) ^ 2)
    (hWB : R * WB + 2 * (U * V) ≤ q * pL + R * R * 2 + q * R)
    (hinc : (b - 1) * (r - U + (r - V) + (n + 1 - d)) ≤ b * (n + 2 + k))
    (hcapV : (b - 1) * (r - V + (n + 1 - d)) ≤ b * r)
    (hsq : (d - 1) ^ 2 + (n + 1 - d) * (1 + (q - 2)) ≤ WB)
    (h3d : 3 * d + (n + 1 - d) * (1 + (q - 2)) ≤ WB)
    (hU1 : r < 2 * U ∧ 3 * U ≤ 2 * r) (hV0 : 2 * V ≤ r) : False := by
  have h4 := atomic_two_mono (m := 4) (by omega) (by omega) hinc
  have h4v := atomic_two_mono (m := 4) (by omega) (by omega) hcapV
  have hpL' : 4 * pL ≤ (n - 5 - q) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
  by_cases hbig : 4 * (n + 1 - d) ≤ r
  · obtain ⟨t, ht⟩ : ∃ t, n = t + 13 := ⟨n - 13, by omega⟩
    obtain ⟨a, ha⟩ : ∃ a, a + k = 3 * n + 1 := ⟨3 * n - k + 1, by omega⟩
    have hsq2 : a ^ 2 ≤ 16 * (d - 1) ^ 2 := by
      have := Nat.pow_le_pow_left (show a ≤ 4 * (d - 1) by omega) 2; linarith
    have h14 : 14 * a ^ 2 ≤ 16 * (R * WB) :=
      (Nat.mul_le_mul_right (a ^ 2) (show 14 ≤ R by omega)).trans
        ((Nat.mul_le_mul_left R hsq2).trans (by
          have := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left R (show (d - 1) ^ 2 ≤ WB by omega))
          linarith))
    rcases (show q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl
    · have hp : 4 * pL ≤ (t + 7) ^ 2 := hpL'.trans (Nat.pow_le_pow_left (by omega) 2)
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [hWB, h14, hp, ha, ht, hR]
    · have hp : 4 * pL ≤ (t + 6) ^ 2 := hpL'.trans (Nat.pow_le_pow_left (by omega) 2)
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [hWB, h14, hp, ha, ht, hR]
    · have hp : 4 * pL ≤ (t + 5) ^ 2 := hpL'.trans (Nat.pow_le_pow_left (by omega) 2)
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [hWB, h14, hp, ha, ht, hR]
  · by_cases hq3' : q = 3
    · subst hq3'
      exact nested_b5_10_q3 h13 hk3 hk4 hR hr hb5 hV hd hpL hWB hcapV (by simpa using hsq)
        (by simpa using h3d) hU1.1 hbig
    · have hq12 : q = 1 ∨ q = 2 := by omega
      have hsq1 : (d - 1) ^ 2 + (n + 1 - d) ≤ WB := by
        have hq0 : q - 2 = 0 := by omega
        rw [hq0] at hsq; linarith
      by_cases h16 : 16 ≤ n
      · exact nested_b5_10_large h16 hk3 hk4 hR hr hq12 hU hV hd hpL' hWB h4 h4v hsq1 hU1 hV0
          hbig
      · exact nested_b5_10_small (by omega) hk3 hk4 hR hr hq12 hU hV hd hpL' hWB h4 h4v hsq1 hU1
          hV0

/-- `b ≥ 5`, `(gU, gV) = (2, 0)`, `q ∈ {1, 2}`. -/
theorem nested_b5_20 {n k R r b q U V d pL WB : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb5 : 5 ≤ b) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hV : V ≤ r) (hd : d ≤ n + 1)
    (hpL : 4 * pL ≤ (n - b - q) ^ 2)
    (hWB : R * WB + 2 * (U * V) ≤ q * pL + R * R * 2 + q * R)
    (hcapV : (b - 1) * (r - V + (n + 1 - d)) ≤ b * r)
    (hsq : (d - 1) ^ 2 + (n + 1 - d) * 2 ≤ WB)
    (h3d : 3 * d + (n + 1 - d) * 2 ≤ WB)
    (hU2 : 2 * r < 3 * U) : False := by
  have h4v := atomic_two_mono (m := 4) (by omega) (by omega) hcapV
  have hpL' : 4 * pL ≤ (n - 5 - q) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
  have hWB' : 4 * (R * WB) + 8 * (U * V) ≤ 8 * (R * R) + q * (n - 5 - q) ^ 2 + 4 * q * R := by
    have hq := Nat.mul_le_mul_left q hpL'
    nlinarith only [hWB, hq]
  obtain ⟨t, ht⟩ : ∃ t, n = t + 13 := ⟨n - 13, by omega⟩
  by_cases hbig : 4 * (n + 1 - d) ≤ r
  · obtain ⟨a, ha⟩ : ∃ a, a + k = 3 * n + 1 := ⟨3 * n - k + 1, by omega⟩
    have hsq2 : a ^ 2 ≤ 16 * (d - 1) ^ 2 := by
      have := Nat.pow_le_pow_left (show a ≤ 4 * (d - 1) by omega) 2; linarith
    have hm := Nat.mul_le_mul_left R (show (d - 1) ^ 2 ≤ WB by omega)
    rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
    · have hp : 4 * pL ≤ (t + 7) ^ 2 := hpL'.trans (Nat.pow_le_pow_left (by omega) 2)
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [hWB, hm, hsq2, hp, ha, ht, hR]
    · have hp : 4 * pL ≤ (t + 6) ^ 2 := hpL'.trans (Nat.pow_le_pow_left (by omega) 2)
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [hWB, hm, hsq2, hp, ha, ht, hR]
  · obtain ⟨v0, hv0_def⟩ : ∃ v0, v0 = 4 * (n + 1 - d) - r := ⟨_, rfl⟩
    have h6UV : v0 * r ≤ 6 * (U * V) := by
      have h1 : v0 ≤ 4 * V := by omega
      have h2 : 2 * r ≤ 3 * U := by omega
      have := Nat.mul_le_mul h1 h2; linarith
    have hcomb : 12 * (R * WB) + 4 * (v0 * r) ≤
        24 * (R * R) + 3 * q * (n - 5 - q) ^ 2 + 12 * q * R := by
      nlinarith only [hWB', h6UV]
    by_cases hd4 : d ≤ 4
    · have hm3 := Nat.mul_le_mul_left R (show 2 * (n + 1) + d ≤ WB by omega)
      rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
      · have hsub : n - 5 - 1 = t + 7 := by omega
        rw [hsub] at hcomb
        rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
        · have hv0_eq : v0 + 4 * d = 3 * t + 41 := by omega
          nlinarith only [hcomb, hm3, hd4, hv0_eq, ht, hR, hr]
        · have hv0_eq : v0 + 4 * d = 3 * t + 40 := by omega
          nlinarith only [hcomb, hm3, hd4, hv0_eq, ht, hR, hr]
      · have hsub : n - 5 - 2 = t + 6 := by omega
        rw [hsub] at hcomb
        rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
        · have hv0_eq : v0 + 4 * d = 3 * t + 41 := by omega
          nlinarith only [hcomb, hm3, hd4, hv0_eq, ht, hR, hr]
        · have hv0_eq : v0 + 4 * d = 3 * t + 40 := by omega
          nlinarith only [hcomb, hm3, hd4, hv0_eq, ht, hR, hr]
    · obtain ⟨d1, hd1_def⟩ : ∃ d1, d1 = d - 1 := ⟨_, rfl⟩
      obtain ⟨nd, hnd_def⟩ : ∃ nd, nd = n - d1 := ⟨_, rfl⟩
      obtain ⟨m, hm_eq⟩ : ∃ m, d1 = m + 4 := ⟨d1 - 4, by omega⟩
      have hlin : 16 + 8 * m ≤ d1 ^ 2 := by nlinarith only [hm_eq]
      have hsq' : d1 ^ 2 + 2 * nd ≤ WB := by
        have h1 : n + 1 - d = nd := by omega
        rw [← hd1_def, h1] at hsq; linarith
      have hmsq := Nat.mul_le_mul_left R (show 16 + 8 * m + 2 * nd ≤ WB by omega)
      have hnd_m : nd + m = t + 9 := by omega
      rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
      · have hsub : n - 5 - 1 = t + 7 := by omega
        rw [hsub] at hcomb
        have hc2 : 12 * (R * (16 + 8 * m + 2 * nd)) + 4 * (v0 * r) ≤
            24 * (R * R) + 3 * (t + 7) ^ 2 + 12 * R := by linarith only [hcomb, hmsq]
        rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
        · have hv0_eq : v0 + 4 * m = 3 * t + 21 := by omega
          have hRt : R = t + 14 := by omega
          have hrt : r = t + 15 := by omega
          rw [hRt, hrt] at hc2
          nlinarith only [hc2, hv0_eq, hnd_m]
        · have hv0_eq : v0 + 4 * m = 3 * t + 20 := by omega
          have hRt : R = t + 15 := by omega
          have hrt : r = t + 16 := by omega
          rw [hRt, hrt] at hc2
          nlinarith only [hc2, hv0_eq, hnd_m]
      · have hsub : n - 5 - 2 = t + 6 := by omega
        rw [hsub] at hcomb
        have hc2 : 12 * (R * (16 + 8 * m + 2 * nd)) + 4 * (v0 * r) ≤
            24 * (R * R) + 6 * (t + 6) ^ 2 + 24 * R := by linarith only [hcomb, hmsq]
        rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
        · have hv0_eq : v0 + 4 * m = 3 * t + 21 := by omega
          have hRt : R = t + 14 := by omega
          have hrt : r = t + 15 := by omega
          rw [hRt, hrt] at hc2
          nlinarith only [hc2, hv0_eq, hnd_m]
        · have hv0_eq : v0 + 4 * m = 3 * t + 20 := by omega
          have hRt : R = t + 15 := by omega
          have hrt : r = t + 16 := by omega
          rw [hRt, hrt] at hc2
          nlinarith only [hc2, hv0_eq, hnd_m]

/-- `b ≥ 5`, `q = 1`, `(gU, gV) = (1, 1)`. -/
theorem nested_b5_11_q1 {n k R r b U V d u v Ffull pL WB : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb5 : 5 ≤ b) (hU : U ≤ r) (hV : V ≤ r) (hd : d ≤ n + 1)
    (huv : u + v + b + 1 ≤ n) (hpL : 4 * pL ≤ (n - b - 1) ^ 2)
    (hWB : R * WB + 2 * (U * V) ≤ pL + R * R * 2 + R)
    (hinc : (b - 1) * (r - U + (r - V) + (n + 1 - d)) ≤ b * (n + 2 + k))
    (hqf : Ffull + (d - 1) + (U + V) ≤ r + 2 + (u + v))
    (h3d : 3 * d + (n + 1 - d - Ffull) * 2 + Ffull ≤ WB) (hFle : Ffull ≤ n + 1 - d)
    (hU1 : r < 2 * U ∧ 3 * U ≤ 2 * r) (hV1 : r < 2 * V ∧ 3 * V ≤ 2 * r) : False := by
  have h4 := atomic_two_mono (m := 4) (by omega) (by omega) hinc
  have hd_lb : 5 * n ≤ 12 * d + 7 * k + 26 := by omega
  have hd1 : 1 ≤ d := by omega
  have h4F : 4 * Ffull + 2 ≤ n + k := by omega
  have h12WB : 26 * n + 4 ≤ 12 * WB + 10 * k := by omega
  have h4UV : (r + 1) ^ 2 ≤ 4 * (U * V) := by
    have h1 : r + 1 ≤ 2 * U := by omega
    have h2 : r + 1 ≤ 2 * V := by omega
    have := Nat.mul_le_mul h1 h2; linarith
  obtain ⟨t, ht⟩ : ∃ t, n = t + 13 := ⟨n - 13, by omega⟩
  have hpL' : 4 * pL ≤ (t + 7) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
  have hm := Nat.mul_le_mul_left R h12WB
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
    nlinarith only [hWB, hm, h4UV, hpL', ht, hR, hr]

/-- `b ≥ 5` with `2(n + 1) ≤ WB` and either `q = 2, (1, 1)` or `q = 1, (2, 1)`. -/
theorem nested_b5_wb2 {n k R r b q U V pL WB : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb5 : 5 ≤ b) (hpL : 4 * pL ≤ (n - b - q) ^ 2)
    (hWB : R * WB + 2 * (U * V) ≤ q * pL + R * R * 2 + q * R)
    (h2D : 2 * (n + 1) ≤ WB)
    (hcase : (q = 2 ∧ (r + 1) ^ 2 ≤ 4 * (U * V)) ∨
      (q = 1 ∧ (2 * r + 1) * (r + 1) ≤ 6 * (U * V))) : False := by
  have hm := Nat.mul_le_mul_left R h2D
  have hrR : r = R + 1 := by omega
  obtain ⟨t, ht⟩ : ∃ t, n = t + 13 := ⟨n - 13, by omega⟩
  rcases hcase with ⟨rfl, hUV⟩ | ⟨rfl, hUV⟩
  · have hpL' : 4 * pL ≤ (t + 6) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    have hR2 : 4 * (R * (2 * (n + 1))) + 2 * (r + 1) ^ 2 ≤ 8 * (R * R) + 2 * (t + 6) ^ 2 + 8 * R :=
      by linarith only [hWB, hm, hUV, hpL']
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · have hRt : R = t + 14 := by omega
      have hrt : r = t + 15 := by omega
      rw [hRt, hrt, ht] at hR2; nlinarith only [hR2]
    · have hRt : R = t + 15 := by omega
      have hrt : r = t + 16 := by omega
      rw [hRt, hrt, ht] at hR2; nlinarith only [hR2]
  · have hpL' : 4 * pL ≤ (t + 7) ^ 2 := hpL.trans (Nat.pow_le_pow_left (by omega) 2)
    have hR2 : 12 * (R * (2 * (n + 1))) + 4 * ((2 * r + 1) * (r + 1)) ≤
        24 * (R * R) + 3 * (t + 7) ^ 2 + 12 * R := by linarith only [hWB, hm, hUV, hpL']
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · have hRt : R = t + 14 := by omega
      have hrt : r = t + 15 := by omega
      rw [hRt, hrt, ht] at hR2; nlinarith only [hR2]
    · have hRt : R = t + 15 := by omega
      have hrt : r = t + 16 := by omega
      rw [hRt, hrt, ht] at hR2; nlinarith only [hR2]

/-- Pure natural-number dispatcher for the complete nested atomic exclusion (`n ≥ 13`). -/
theorem nested_atomic_dispatch {n k R r b q U V d u v Ffull pL W WB q₁ q₂ : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb3 : 3 ≤ b) (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hqle : q₂ ≤ q₁) (hq1_le : q₁ ≤ 4)
    (hU : U ≤ r) (hV : V ≤ r) (hd : d ≤ n + 1) (hFle : Ffull ≤ n + 1 - d)
    (huv : u + v + b + q ≤ n) (hpL : 4 * pL ≤ (n - b - q) ^ 2)
    (hVau : 12 * n + 4 ≤ 3 * W)
    (hW : R * W + 2 * (U * V) ≤ b * (U * V) + q * pL + R * R * 2 + R * (2 * b + q))
    (hWB : R * WB + 2 * (U * V) ≤ q * pL + R * R * 2 + q * R)
    (hinc : (b - 1) * (r - U + (r - V) + (n + 1 - d)) ≤ b * (n + 2 + k))
    (hcapV : (b - 1) * (r - V + (n + 1 - d)) ≤ b * r)
    (hqf3 : Ffull + (d - 1) + (U + V) ≤ r + 2 + (u + v))
    (hlow : max ((d - 1) ^ 2) (3 * d) + (n + 1 - d - Ffull) * (q₁ + q₂ + (q - 2)) +
      Ffull * ((q₁ - 1) + (q₂ - 1) + q) ≤ WB)
    (hbu : (q₁ = 0 → 2 * U ≤ r) ∧ (q₁ = 1 → r < 2 * U ∧ 3 * U ≤ 2 * r) ∧
      (q₁ = 2 → 2 * r < 3 * U ∧ 5 * U ≤ 4 * r))
    (hbv : (q₂ = 0 → 2 * V ≤ r) ∧ (q₂ = 1 → r < 2 * V ∧ 3 * V ≤ 2 * r)) : False := by
  by_cases h3act : 3 ≤ q₁ + q₂ + (q - 2) ∧ 3 ≤ (q₁ - 1) + (q₂ - 1) + q
  · have h3D : 3 * (n + 1) ≤ WB := by
      have h1 : 3 * d ≤ max ((d - 1) ^ 2) (3 * d) := le_max_right _ _
      have h2 : (n + 1 - d - Ffull) * 3 ≤ (n + 1 - d - Ffull) * (q₁ + q₂ + (q - 2)) :=
        Nat.mul_le_mul_left _ h3act.1
      have h3 : Ffull * 3 ≤ Ffull * ((q₁ - 1) + (q₂ - 1) + q) :=
        Nat.mul_le_mul_left _ h3act.2
      omega
    exact nested_min_act_three_arith h13 hk3 hk4 hR hb3 hq1 hq4 hpL hWB h3D
  · have h3d_base : 3 * d + (n + 1 - d - Ffull) * (q₁ + q₂ + (q - 2)) +
        Ffull * ((q₁ - 1) + (q₂ - 1) + q) ≤ WB :=
      (Nat.add_le_add_right (Nat.add_le_add_right (le_max_right _ _) _) _).trans hlow
    have hsq_base : (d - 1) ^ 2 + (n + 1 - d - Ffull) * (q₁ + q₂ + (q - 2)) +
        Ffull * ((q₁ - 1) + (q₂ - 1) + q) ≤ WB :=
      (Nat.add_le_add_right (Nat.add_le_add_right (le_max_left _ _) _) _).trans hlow
    have h12 : (q = 1 ∧ q₁ = 0 ∧ q₂ = 0) ∨ (q = 1 ∧ q₁ = 1 ∧ q₂ = 0) ∨
        (q = 1 ∧ q₁ = 1 ∧ q₂ = 1) ∨ (q = 1 ∧ q₁ = 2 ∧ q₂ = 0) ∨ (q = 1 ∧ q₁ = 2 ∧ q₂ = 1) ∨
        (q = 2 ∧ q₁ = 0 ∧ q₂ = 0) ∨ (q = 2 ∧ q₁ = 1 ∧ q₂ = 0) ∨
        (q = 2 ∧ q₁ = 1 ∧ q₂ = 1) ∨ (q = 2 ∧ q₁ = 2 ∧ q₂ = 0) ∨
        (q = 3 ∧ q₁ = 0 ∧ q₂ = 0) ∨ (q = 3 ∧ q₁ = 1 ∧ q₂ = 0) ∨
        (q = 4 ∧ q₁ = 0 ∧ q₂ = 0) := by
      have hq2 : q₂ ≤ 2 := by
        by_contra h
        have h3a : 3 ≤ q₂ := by omega
        have h3b : 3 ≤ q₁ := le_trans h3a hqle
        have h3c : 3 ≤ (q₁ - 1) + (q₂ - 1) + q := by omega
        have h3d : 3 ≤ q₁ + q₂ + (q - 2) := by omega
        exact h3act ⟨h3d, h3c⟩
      have hq1' : q₁ ≤ 2 := by
        by_contra h
        have h3a : 3 ≤ q₁ := by omega
        have h3c : 3 ≤ (q₁ - 1) + (q₂ - 1) + q := by omega
        have h3d : 3 ≤ q₁ + q₂ + (q - 2) := by omega
        exact h3act ⟨h3d, h3c⟩
      have hneg : ¬ (3 ≤ q₁ + q₂ + (q - 2) ∧ 3 ≤ (q₁ - 1) + (q₂ - 1) + q) := h3act
      rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with hq | hq | hq | hq
      · rcases (show q₁ = 0 ∨ q₁ = 1 ∨ q₁ = 2 by omega) with rfl | rfl | rfl
        · rcases (show q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 by omega) with rfl | rfl | rfl
          · exact 
              Or.inl ⟨hq, rfl, rfl⟩
          · exact absurd hqle (by omega)
          · exact absurd hqle (by omega)
        · rcases (show q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 by omega) with rfl | rfl | rfl
          · exact Or.inr (
              Or.inl ⟨hq, rfl, rfl⟩)
          · exact Or.inr (Or.inr (
              Or.inl ⟨hq, rfl, rfl⟩))
          · exact absurd hqle (by omega)
        · rcases (show q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 by omega) with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (
              Or.inl ⟨hq, rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (
              Or.inl ⟨hq, rfl, rfl⟩))))
          · exact absurd ⟨by omega, by omega⟩ hneg
      · rcases (show q₁ = 0 ∨ q₁ = 1 ∨ q₁ = 2 by omega) with rfl | rfl | rfl
        · rcases (show q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 by omega) with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
              Or.inl ⟨hq, rfl, rfl⟩)))))
          · exact absurd hqle (by omega)
          · exact absurd hqle (by omega)
        · rcases (show q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 by omega) with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
              Or.inl ⟨hq, rfl, rfl⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
              Or.inl ⟨hq, rfl, rfl⟩)))))))
          · exact absurd hqle (by omega)
        · rcases (show q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 by omega) with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
              Or.inl ⟨hq, rfl, rfl⟩))))))))
          · exact absurd ⟨by omega, by omega⟩ hneg
          · exact absurd ⟨by omega, by omega⟩ hneg
      · rcases (show q₁ = 0 ∨ q₁ = 1 ∨ q₁ = 2 by omega) with rfl | rfl | rfl
        · rcases (show q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 by omega) with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
              Or.inl ⟨hq, rfl, rfl⟩)))))))))
          · exact absurd hqle (by omega)
          · exact absurd hqle (by omega)
        · rcases (show q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 by omega) with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
              Or.inl ⟨hq, rfl, rfl⟩))))))))))
          · exact absurd ⟨by omega, by omega⟩ hneg
          · exact absurd hqle (by omega)
        · rcases (show q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 by omega) with rfl | rfl | rfl
          · exact absurd ⟨by omega, by omega⟩ hneg
          · exact absurd ⟨by omega, by omega⟩ hneg
          · exact absurd ⟨by omega, by omega⟩ hneg
      · rcases (show q₁ = 0 ∨ q₁ = 1 ∨ q₁ = 2 by omega) with rfl | rfl | rfl
        · rcases (show q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 by omega) with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
            Or.inr (
              ⟨hq, rfl, rfl⟩)))))))))))
          · exact absurd hqle (by omega)
          · exact absurd hqle (by omega)
        · rcases (show q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 by omega) with rfl | rfl | rfl
          · exact absurd ⟨by omega, by omega⟩ hneg
          · exact absurd ⟨by omega, by omega⟩ hneg
          · exact absurd hqle (by omega)
        · rcases (show q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 by omega) with rfl | rfl | rfl
          · exact absurd ⟨by omega, by omega⟩ hneg
          · exact absurd ⟨by omega, by omega⟩ hneg
          · exact absurd ⟨by omega, by omega⟩ hneg
    by_cases hb5 : 5 ≤ b
    · rcases h12 with ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ |
        ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ |
        ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩
      · subst hq; subst h1; subst h2
        exact nested_b5_00 h13 hk3 hk4 hR hr hb5 hq1 hq4 hU hV hd hpL hWB hinc
          (by omega) (hbu.1 rfl) (hbv.1 rfl)
      · subst hq; subst h1; subst h2
        exact nested_b5_10 h13 hk3 hk4 hR hr hb5 hq1 (by omega) hU hV hd hpL hWB hinc hcapV
          (by omega) (by omega) (hbu.2.1 rfl) (hbv.1 rfl)
      · subst hq; subst h1; subst h2
        exact nested_b5_11_q1 h13 hk3 hk4 hR hr hb5 hU hV hd huv hpL (by simpa using hWB) hinc
          hqf3 (by simpa using h3d_base) hFle (hbu.2.1 rfl) (hbv.2 rfl)
      · subst hq; subst h1; subst h2
        exact nested_b5_20 h13 hk3 hk4 hR hr hb5 hq1 (by omega) hV hd hpL hWB hcapV
          (by omega) (by omega) (hbu.2.2 rfl).1
      · subst hq; subst h1; subst h2
        have hUV : (2 * r + 1) * (r + 1) ≤ 6 * (U * V) := by
          have := Nat.mul_le_mul (show 2 * r + 1 ≤ 3 * U by have := (hbu.2.2 rfl).1; omega)
            (show r + 1 ≤ 2 * V by have := (hbv.2 rfl).1; omega)
          linarith
        exact nested_b5_wb2 h13 hk3 hk4 hR hr hb5 hpL hWB (by omega) (Or.inr ⟨rfl, hUV⟩)
      · subst hq; subst h1; subst h2
        exact nested_b5_00 h13 hk3 hk4 hR hr hb5 hq1 hq4 hU hV hd hpL hWB hinc
          (by omega) (hbu.1 rfl) (hbv.1 rfl)
      · subst hq; subst h1; subst h2
        exact nested_b5_10 h13 hk3 hk4 hR hr hb5 hq1 (by omega) hU hV hd hpL hWB hinc hcapV
          (by omega) (by omega) (hbu.2.1 rfl) (hbv.1 rfl)
      · subst hq; subst h1; subst h2
        have hUV : (r + 1) ^ 2 ≤ 4 * (U * V) := by
          have := Nat.mul_le_mul (show r + 1 ≤ 2 * U by have := (hbu.2.1 rfl).1; omega)
            (show r + 1 ≤ 2 * V by have := (hbv.2 rfl).1; omega)
          linarith
        exact nested_b5_wb2 h13 hk3 hk4 hR hr hb5 hpL hWB (by omega) (Or.inl ⟨rfl, hUV⟩)
      · subst hq; subst h1; subst h2
        exact nested_b5_20 h13 hk3 hk4 hR hr hb5 hq1 (by omega) hV hd hpL hWB hcapV
          (by omega) (by omega) (hbu.2.2 rfl).1
      · subst hq; subst h1; subst h2
        exact nested_b5_00 h13 hk3 hk4 hR hr hb5 hq1 hq4 hU hV hd hpL hWB hinc
          (by omega) (hbu.1 rfl) (hbv.1 rfl)
      · subst hq; subst h1; subst h2
        exact nested_b5_10 h13 hk3 hk4 hR hr hb5 hq1 (by omega) hU hV hd hpL hWB hinc hcapV
          (by omega) (by omega) (hbu.2.1 rfl) (hbv.1 rfl)
      · subst hq; subst h1; subst h2
        exact nested_b5_00 h13 hk3 hk4 hR hr hb5 hq1 hq4 hU hV hd hpL hWB hinc
          (by omega) (hbu.1 rfl) (hbv.1 rfl)
    · rcases (show b = 3 ∨ b = 4 by omega) with rfl | rfl
      · refine nested_b3_small_arith h13 hk3 hk4 hR hr hVau hW hpL ?_
        rcases h12 with ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ |
          ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ |
          ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩
        · subst hq; subst h1; subst h2
          exact Or.inl ⟨rfl, by nlinarith only [hbu.1 rfl, hbv.1 rfl]⟩
        · subst hq; subst h1; subst h2
          exact Or.inl ⟨rfl, by nlinarith only [(hbu.2.1 rfl).2, hbv.1 rfl]⟩
        · subst hq; subst h1; subst h2
          exact Or.inl ⟨rfl, by nlinarith only [(hbu.2.1 rfl).2, (hbv.2 rfl).2]⟩
        · subst hq; subst h1; subst h2
          exact Or.inl ⟨rfl, by nlinarith only [(hbu.2.2 rfl).2, hbv.1 rfl]⟩
        · subst hq; subst h1; subst h2
          exact Or.inl ⟨rfl, by nlinarith only [(hbu.2.2 rfl).2, (hbv.2 rfl).2]⟩
        · subst hq; subst h1; subst h2
          exact Or.inr (Or.inl ⟨rfl, by nlinarith only [hbu.1 rfl, hbv.1 rfl]⟩)
        · subst hq; subst h1; subst h2
          exact Or.inr (Or.inl ⟨rfl, by nlinarith only [(hbu.2.1 rfl).2, hbv.1 rfl]⟩)
        · subst hq; subst h1; subst h2
          exact Or.inr (Or.inl ⟨rfl, by nlinarith only [(hbu.2.1 rfl).2, (hbv.2 rfl).2]⟩)
        · subst hq; subst h1; subst h2
          exact Or.inr (Or.inl ⟨rfl, by nlinarith only [(hbu.2.2 rfl).2, hbv.1 rfl]⟩)
        · subst hq; subst h1; subst h2
          exact Or.inr (Or.inr (Or.inl ⟨rfl, by nlinarith only [hbu.1 rfl, hbv.1 rfl]⟩))
        · subst hq; subst h1; subst h2
          exact Or.inr (Or.inr (Or.inl ⟨rfl, by nlinarith only [(hbu.2.1 rfl).2, hbv.1 rfl]⟩))
        · subst hq; subst h1; subst h2
          exact Or.inr (Or.inr (Or.inr ⟨rfl, by nlinarith only [hbu.1 rfl, hbv.1 rfl]⟩))
      · refine nested_b4_small_arith h13 hk3 hk4 hR hr hq1 hVau hW hWB hpL ?_
        rcases h12 with ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ |
          ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ |
          ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hq, by nlinarith only [hbu.1 h1, hbv.1 h2]⟩))
        · exact Or.inr (Or.inr (Or.inl
            ⟨hq, by nlinarith only [(hbu.2.1 h1).2, hbv.1 h2]⟩))
        · refine Or.inr (Or.inl ⟨hq, ?_⟩)
          have hU1 := (hbu.2.1 h1).1
          have hV1 := (hbv.2 h2).1
          rw [hq, h1, h2] at h3d_base
          omega
        · exact Or.inl ⟨by omega, by rw [hq, h1, h2] at h3d_base; omega⟩
        · exact Or.inl ⟨by omega, by rw [hq, h1, h2] at h3d_base; omega⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, by nlinarith only [hbu.1 h1, hbv.1 h2]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hq, by nlinarith only [(hbu.2.1 h1).2, hbv.1 h2]⟩)))
        · exact Or.inl ⟨by omega, by rw [hq, h1, h2] at h3d_base; omega⟩
        · exact Or.inl ⟨by omega, by rw [hq, h1, h2] at h3d_base; omega⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hq, by nlinarith only [hbu.1 h1, hbv.1 h2]⟩))))
        · exact Or.inl ⟨by omega, by rw [hq, h1, h2] at h3d_base; omega⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hq, by nlinarith only [hbu.1 h1, hbv.1 h2]⟩))))

end FranklHeightSix
