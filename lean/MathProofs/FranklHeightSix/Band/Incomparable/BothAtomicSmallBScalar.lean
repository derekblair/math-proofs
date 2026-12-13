import MathProofs.FranklHeightSix.Band.Incomparable.OneAttachedScalar

/-!
# Incomparable both-atomic exclusion: single-sided `c ≥ 5` scalar arithmetic

Pure natural-number arithmetic refuting an incomparable both-atomic `TwoZero` pair in bands
`k = 3, 4` when `c ≥ 5` and `b - h ≤ 4` (WLOG X-sides disjoint `u_B + u_C ≤ R`):

* `both_atomic_b3_c5_arith`: `b - h ≤ 3` and `c ≥ 5`, for all `n ≥ 13`.
* `both_atomic_b4_c5_arith`: `b - h = 4` and `c ≥ 5`, for all `n ≥ 18`.
-/

namespace FranklHeightSix

/-- Tangent-line lower bound on `(d - 1) ^ 2` at `d₀ ≥ 1`:
`2 * (d₀ - 1) * d ≤ (d - 1) ^ 2 + (d₀ - 1) * (d₀ + 1)`. -/
theorem sq_pred_tangent (d d₀ : ℕ) (h0 : 1 ≤ d₀) :
    2 * (d₀ - 1) * d ≤ (d - 1) ^ 2 + (d₀ - 1) * (d₀ + 1) := by
  rcases d with _ | d
  · simp only [Nat.mul_zero, Nat.zero_le]
  · simp only [Nat.add_sub_cancel]
    have h1 : d₀ = (d₀ - 1) + 1 := by omega
    set a := d₀ - 1
    have hsq : 0 ≤ ((d : ℤ) - (a : ℤ)) ^ 2 := sq_nonneg _
    have h2 : (2 * a * (d + 1) : ℤ) ≤ (d : ℤ) ^ 2 + (a * (a + 2) : ℤ) := by nlinarith only [hsq]
    have h3 : (a : ℕ) * (d₀ + 1) = a * (a + 2) := by rw [h1]
    rw [h3]
    zify
    exact h2

/-- Helper for single-sided `c ≥ 5` when `q_u + q_v ≥ bh` (`bh = 3, n ≥ 13` or `bh = 4, n ≥ 18`). -/
theorem both_atomic_c5_qge_arith {n k R r bh c uC vC dC WC q : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hbh : bh = 3 ∨ (bh = 4 ∧ 18 ≤ n)) (hc5 : 5 ≤ c) (hq : bh ≤ q)
    (hu : 1 ≤ uC) (hd : dC ≤ n + 1)
    (hI1 : R * WC + 2 * (uC * vC) + (bh - 2) * (R * uC) ≤ bh * (R * R) + bh * R)
    (hcapU : (c - 1) * (r - uC + (n + 1 - dC)) ≤ c * r)
    (hlow : max ((dC - 1) ^ 2) (3 * dC) + (n + 1 - dC) * q ≤ WC)
    (hv_if_u0 : 2 * uC ≤ r → 4 * r < 5 * vC) : False := by
  have h4u := atomic_two_mono (m := 4) (by omega) (by omega) hcapU
  have hsq : (dC - 1) ^ 2 + (n + 1 - dC) * bh ≤ WC := by
    have h1 := Nat.add_le_add_right (le_max_left ((dC - 1) ^ 2) (3 * dC)) ((n + 1 - dC) * q)
    have h2 := Nat.mul_le_mul_left (n + 1 - dC) hq
    omega
  have h3d : 3 * dC + (n + 1 - dC) * bh ≤ WC := by
    have h1 := Nat.add_le_add_right (le_max_right ((dC - 1) ^ 2) (3 * dC)) ((n + 1 - dC) * q)
    have h2 := Nat.mul_le_mul_left (n + 1 - dC) hq
    omega
  rcases hbh with rfl | ⟨rfl, h18⟩
  · have hI1' : R * WC + 2 * (uC * vC) + R * uC ≤ 3 * (R * R) + 3 * R := by simpa using hI1
    have h3D : 3 * (n + 1) ≤ WC := by omega
    have hu6 : uC ≤ 6 := by
      have h1 : WC + uC ≤ 3 * (R + 1) :=
        Nat.le_of_mul_le_mul_left (c := R) (by nlinarith only [hI1']) (by omega)
      omega
    have hv3 := hv_if_u0 (by omega)
    have hu2 : uC ≤ 2 := by
      have hpc : 4 * R * uC ≤ 5 * (uC * vC) := by
        have := Nat.mul_le_mul_left uC (show 4 * R ≤ 5 * vC by omega); nlinarith
      have h1 : 5 * WC + 13 * uC ≤ 15 * (R + 1) :=
        Nat.le_of_mul_le_mul_left (c := R) (by nlinarith only [hI1', hpc]) (by omega)
      omega
    obtain ⟨a, ha⟩ : ∃ a, a + k + 7 = 3 * n := ⟨3 * n - k - 7, by omega⟩
    have hsq2 : a ^ 2 ≤ 16 * (dC - 1) ^ 2 := by
      have := Nat.pow_le_pow_left (show a ≤ 4 * (dC - 1) by omega) 2; linarith
    have hWC_ub : WC ≤ 3 * R + 3 :=
      Nat.le_of_mul_le_mul_left (by nlinarith only [hI1'] : R * WC ≤ R * (3 * R + 3)) (by omega)
    obtain ⟨t, ht⟩ : ∃ t, n = t + 13 := ⟨n - 13, by omega⟩
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hsq, hsq2, hWC_ub, ha, ht, hR, hd]
  · have hI1' : R * WC + 2 * (uC * vC) + 2 * (R * uC) ≤ 4 * (R * R) + 4 * R := by simpa using hI1
    have hWC_ub : WC ≤ 4 * R + 4 :=
      Nat.le_of_mul_le_mul_left (by nlinarith only [hI1'] : R * WC ≤ R * (4 * R + 4)) (by omega)
    have h4D : 4 * n ≤ WC := by
      by_cases hd5 : 5 ≤ dC
      · have htan := sq_pred_tangent dC 5 (by omega)
        omega
      · omega
    have hu6 : uC ≤ 6 := by
      have h1 : WC + 2 * uC ≤ 4 * (R + 1) :=
        Nat.le_of_mul_le_mul_left (c := R) (by nlinarith only [hI1']) (by omega)
      omega
    have hv3 := hv_if_u0 (by omega)
    have hu3 : uC ≤ 3 := by
      have hpc : 4 * R * uC ≤ 5 * (uC * vC) := by
        have := Nat.mul_le_mul_left uC (show 4 * R ≤ 5 * vC by omega); nlinarith
      have h1 : 5 * WC + 18 * uC ≤ 20 * (R + 1) :=
        Nat.le_of_mul_le_mul_left (c := R) (by nlinarith only [hI1', hpc]) (by omega)
      omega
    obtain ⟨a, ha⟩ : ∃ a, a + k + 11 = 3 * n := ⟨3 * n - k - 11, by omega⟩
    have hsq2 : a ^ 2 ≤ 16 * (dC - 1) ^ 2 := by
      have := Nat.pow_le_pow_left (show a ≤ 4 * (dC - 1) by omega) 2; linarith
    obtain ⟨t, ht⟩ : ∃ t, n = t + 18 := ⟨n - 18, by omega⟩
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hsq, hsq2, hWC_ub, ha, ht, hR, hd]

/-! ### `b - h ≤ 3, c ≥ 5` subcases (`n ≥ 13`) -/

theorem both_atomic_b3_c5_01 {n k R r uC vC dC WC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hd : dC ≤ n + 1) (hI1 : R * WC + 2 * (uC * vC) + R * uC ≤ 3 * (R * R) + 3 * R)
    (h4 : 4 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 5 * (n + 1 + k) + 1)
    (huR : uC ≤ r) (hvR : vC ≤ r) (hsq : (dC - 1) ^ 2 + (n + 1 - dC) ≤ WC)
    (hu0 : 2 * uC ≤ r) (hv1 : r < 2 * vC ∧ 3 * vC ≤ 2 * r) : False := by
  have hRc : WC + 2 * uC ≤ 3 * (R + 1) := by
    have hpc : R * uC ≤ 2 * (uC * vC) := by
      have := Nat.mul_le_mul_left uC (show R ≤ 2 * vC by omega); nlinarith
    exact Nat.le_of_mul_le_mul_left (by nlinarith only [hI1, hpc]) (by omega)
  have hd_pos : 1 ≤ dC := by omega
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 + 1 = dC := ⟨dC - 1, by omega⟩
  obtain ⟨nd, hnd⟩ : ∃ nd, nd + d1 = n := ⟨n - d1, by omega⟩
  have hsq' : d1 ^ 2 + nd ≤ WC := by
    have h1 : dC - 1 = d1 := by omega
    have h2 : n + 1 - dC = nd := by omega
    rw [h1, h2] at hsq; exact hsq
  rcases (show n = 13 ∨ n = 14 ∨ n = 15 ∨ 16 ≤ n by omega) with rfl | rfl | rfl | h16
  · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 5 := ⟨d1 - 5, by omega⟩
      have hu' : 12 ≤ uC + (m + 5) := by omega
      have h1 : (m + 5) ^ 2 + nd + 2 * uC ≤ 45 := by omega
      nlinarith only [h1, hnd, hu']
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 5 := ⟨d1 - 5, by omega⟩
      have hu' : 13 ≤ uC + (m + 5) := by omega
      have h1 : (m + 5) ^ 2 + nd + 2 * uC ≤ 48 := by omega
      nlinarith only [h1, hnd, hu']
  · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 6 := ⟨d1 - 6, by omega⟩
      have hu' : 14 ≤ uC + (m + 6) := by omega
      have h1 : (m + 6) ^ 2 + nd + 2 * uC ≤ 48 := by omega
      nlinarith only [h1, hnd, hu']
    · rcases (show d1 = 5 ∨ 6 ≤ d1 by omega) with rfl | hd6
      · have hR' : R = 16 := by omega
        have hPC : 88 ≤ uC * vC :=
          Nat.mul_le_mul (show 8 ≤ uC by omega) (show 11 ≤ vC by omega)
        have hRu : 16 * 8 ≤ 16 * uC := Nat.mul_le_mul_left 16 (show 8 ≤ uC by omega)
        have hWC : 16 * 34 ≤ 16 * WC := Nat.mul_le_mul_left 16 (by omega)
        rw [hR'] at hI1; omega
      · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 6 := ⟨d1 - 6, by omega⟩
        have hu' : 13 ≤ uC + (m + 6) := by omega
        have h1 : (m + 6) ^ 2 + nd + 2 * uC ≤ 51 := by omega
        nlinarith only [h1, hnd, hu']
  · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 6 := ⟨d1 - 6, by omega⟩
      have hu' : 14 ≤ uC + (m + 6) := by omega
      have h1 : (m + 6) ^ 2 + nd + 2 * uC ≤ 51 := by omega
      nlinarith only [h1, hnd, hu']
    · rcases (show d1 = 5 ∨ 6 ≤ d1 by omega) with rfl | hd6
      · have hR' : R = 17 := by omega
        have hPC : 99 ≤ uC * vC :=
          Nat.mul_le_mul (show 9 ≤ uC by omega) (show 11 ≤ vC by omega)
        have hRu : 17 * 9 ≤ 17 * uC := Nat.mul_le_mul_left 17 (show 9 ≤ uC by omega)
        have hWC : 17 * 35 ≤ 17 * WC := Nat.mul_le_mul_left 17 (by omega)
        rw [hR'] at hI1; omega
      · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 6 := ⟨d1 - 6, by omega⟩
        have hu' : 14 ≤ uC + (m + 6) := by omega
        have h1 : (m + 6) ^ 2 + nd + 2 * uC ≤ 54 := by omega
        nlinarith only [h1, hnd, hu']
  · obtain ⟨s, rfl⟩ : ∃ s, n = s + 16 := ⟨n - 16, by omega⟩
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, hm⟩ : ∃ m, 12 * d1 = 7 * s + 69 + m := ⟨12 * d1 - (7 * s + 69), by omega⟩
      have hcomb : (12 * d1) ^ 2 + 144 * nd + 24 * (12 * uC) ≤ 432 * (s + 18) := by
        have h1 : 144 * d1 ^ 2 = (12 * d1) ^ 2 := by ring
        omega
      have hu_lb : 13 * s + 177 ≤ 12 * uC + 12 * d1 := by omega
      nlinarith only [hm, hcomb, hnd, hu_lb]
    · obtain ⟨m, hm⟩ : ∃ m, 12 * d1 = 7 * s + 64 + m := ⟨12 * d1 - (7 * s + 64), by omega⟩
      have hcomb : (12 * d1) ^ 2 + 144 * nd + 24 * (12 * uC) ≤ 432 * (s + 19) := by
        have h1 : 144 * d1 ^ 2 = (12 * d1) ^ 2 := by ring
        omega
      have hu_lb : 13 * s + 178 ≤ 12 * uC + 12 * d1 := by omega
      nlinarith only [hm, hcomb, hnd, hu_lb]

theorem both_atomic_b3_c5_10 {n k R r uC vC dC WC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hd : dC ≤ n + 1) (hI1 : R * WC + 2 * (uC * vC) + R * uC ≤ 3 * (R * R) + 3 * R)
    (h4 : 4 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 5 * (n + 1 + k) + 1)
    (huR : uC ≤ r) (hvR : vC ≤ r) (hsq : (dC - 1) ^ 2 + (n + 1 - dC) ≤ WC)
    (hu1 : r < 2 * uC ∧ 3 * uC ≤ 2 * r) (hv0 : 2 * vC ≤ r) : False := by
  have hRc : 2 * WC + 2 * vC + (r + 1) ≤ 6 * (R + 1) := by
    have hpc : R * vC ≤ 2 * (uC * vC) := by
      have := Nat.mul_le_mul_right vC (show R ≤ 2 * uC by omega); nlinarith
    have hru : R * (r + 1) ≤ 2 * (R * uC) := by
      have := Nat.mul_le_mul_left R (show r + 1 ≤ 2 * uC by omega); linarith
    exact Nat.le_of_mul_le_mul_left (by nlinarith only [hI1, hpc, hru]) (by omega)
  have hd_pos : 1 ≤ dC := by omega
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 + 1 = dC := ⟨dC - 1, by omega⟩
  obtain ⟨nd, hnd⟩ : ∃ nd, nd + d1 = n := ⟨n - d1, by omega⟩
  have hsq' : d1 ^ 2 + nd ≤ WC := by
    have h1 : dC - 1 = d1 := by omega
    have h2 : n + 1 - dC = nd := by omega
    rw [h1, h2] at hsq; exact hsq
  rcases (show n = 13 ∨ n = 14 ∨ n = 15 ∨ 16 ≤ n by omega) with rfl | rfl | rfl | h16
  · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 5 := ⟨d1 - 5, by omega⟩
      have hv' : 12 ≤ vC + (m + 5) := by omega
      have h1 : 2 * (m + 5) ^ 2 + 2 * nd + 2 * vC ≤ 74 := by omega
      nlinarith only [h1, hnd, hv']
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 5 := ⟨d1 - 5, by omega⟩
      have hv' : 13 ≤ vC + (m + 5) := by omega
      have h1 : 2 * (m + 5) ^ 2 + 2 * nd + 2 * vC ≤ 79 := by omega
      nlinarith only [h1, hnd, hv']
  · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 6 := ⟨d1 - 6, by omega⟩
      have hv' : 14 ≤ vC + (m + 6) := by omega
      have h1 : 2 * (m + 6) ^ 2 + 2 * nd + 2 * vC ≤ 79 := by omega
      nlinarith only [h1, hnd, hv']
    · rcases (show d1 = 5 ∨ 6 ≤ d1 by omega) with rfl | hd6
      · have hR' : R = 16 := by omega
        have hPC : 88 ≤ uC * vC :=
          Nat.mul_le_mul (show 11 ≤ uC by omega) (show 8 ≤ vC by omega)
        have hRu : 16 * 11 ≤ 16 * uC := Nat.mul_le_mul_left 16 (show 11 ≤ uC by omega)
        have hWC : 16 * 34 ≤ 16 * WC := Nat.mul_le_mul_left 16 (by omega)
        rw [hR'] at hI1; omega
      · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 6 := ⟨d1 - 6, by omega⟩
        have hv' : 13 ≤ vC + (m + 6) := by omega
        have h1 : 2 * (m + 6) ^ 2 + 2 * nd + 2 * vC ≤ 84 := by omega
        nlinarith only [h1, hnd, hv']
  · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 6 := ⟨d1 - 6, by omega⟩
      have hv' : 14 ≤ vC + (m + 6) := by omega
      have h1 : 2 * (m + 6) ^ 2 + 2 * nd + 2 * vC ≤ 84 := by omega
      nlinarith only [h1, hnd, hv']
    · rcases (show d1 = 5 ∨ 6 ≤ d1 by omega) with rfl | hd6
      · have hR' : R = 17 := by omega
        have hPC : 99 ≤ uC * vC :=
          Nat.mul_le_mul (show 11 ≤ uC by omega) (show 9 ≤ vC by omega)
        have hRu : 17 * 11 ≤ 17 * uC := Nat.mul_le_mul_left 17 (show 11 ≤ uC by omega)
        have hWC : 17 * 35 ≤ 17 * WC := Nat.mul_le_mul_left 17 (by omega)
        rw [hR'] at hI1; omega
      · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 6 := ⟨d1 - 6, by omega⟩
        have hv' : 14 ≤ vC + (m + 6) := by omega
        have h1 : 2 * (m + 6) ^ 2 + 2 * nd + 2 * vC ≤ 89 := by omega
        nlinarith only [h1, hnd, hv']
  · obtain ⟨s, rfl⟩ : ∃ s, n = s + 16 := ⟨n - 16, by omega⟩
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, hm⟩ : ∃ m, 12 * d1 = 7 * s + 69 + m := ⟨12 * d1 - (7 * s + 69), by omega⟩
      have hcomb : 2 * (12 * d1) ^ 2 + 288 * nd + 24 * (12 * vC) ≤ 720 * s + 12816 := by
        have h1 : 144 * d1 ^ 2 = (12 * d1) ^ 2 := by ring
        omega
      have hv_lb : 13 * s + 177 ≤ 12 * vC + 12 * d1 := by omega
      nlinarith only [hm, hcomb, hnd, hv_lb]
    · obtain ⟨m, hm⟩ : ∃ m, 12 * d1 = 7 * s + 64 + m := ⟨12 * d1 - (7 * s + 64), by omega⟩
      have hcomb : 2 * (12 * d1) ^ 2 + 288 * nd + 24 * (12 * vC) ≤ 720 * s + 13536 := by
        have h1 : 144 * d1 ^ 2 = (12 * d1) ^ 2 := by ring
        omega
      have hv_lb : 13 * s + 178 ≤ 12 * vC + 12 * d1 := by omega
      nlinarith only [hm, hcomb, hnd, hv_lb]

theorem both_atomic_b3_c5_02 {n k R r uC vC dC WC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hd : dC ≤ n + 1) (hI1 : R * WC + 2 * (uC * vC) + R * uC ≤ 3 * (R * R) + 3 * R)
    (h4 : 4 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 5 * (n + 1 + k) + 1)
    (huR : uC ≤ r) (hvR : vC ≤ r)
    (hsq : (dC - 1) ^ 2 + (n + 1 - dC) * 2 ≤ WC) (h3d : 3 * dC + (n + 1 - dC) * 2 ≤ WC)
    (hu0 : 2 * uC ≤ r) (hv2 : 2 * r < 3 * vC ∧ 5 * vC ≤ 4 * r) : False := by
  have hRc : 3 * WC + 7 * uC ≤ 9 * (R + 1) := by
    have hpc : 2 * R * uC ≤ 3 * (uC * vC) := by
      have := Nat.mul_le_mul_left uC (show 2 * R ≤ 3 * vC by omega); nlinarith
    exact Nat.le_of_mul_le_mul_left (c := R) (by nlinarith only [hI1, hpc]) (by omega)
  have hd_pos : 1 ≤ dC := by omega
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 + 1 = dC := ⟨dC - 1, by omega⟩
  obtain ⟨nd, hnd⟩ : ∃ nd, nd + d1 = n := ⟨n - d1, by omega⟩
  have hsq' : d1 ^ 2 + 2 * nd ≤ WC := by
    have h1 : dC - 1 = d1 := by omega
    have h2 : n + 1 - dC = nd := by omega
    rw [h1, h2] at hsq; linarith
  rcases (show n = 13 ∨ n = 14 ∨ 15 ≤ n by omega) with rfl | rfl | h15
  · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · rcases (show dC = 4 ∨ 5 ≤ dC by omega) with rfl | hd5
      · omega
      · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 4 := ⟨d1 - 4, by omega⟩
        have hu' : 10 ≤ uC + (m + 4) := by omega
        have h1 : 3 * (m + 4) ^ 2 + 6 * nd + 7 * uC ≤ 135 := by omega
        nlinarith only [h1, hnd, hu']
    · rcases (show dC = 4 ∨ 5 ≤ dC by omega) with rfl | hd5
      · omega
      · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 4 := ⟨d1 - 4, by omega⟩
        have hu' : 11 ≤ uC + (m + 4) := by omega
        have h1 : 3 * (m + 4) ^ 2 + 6 * nd + 7 * uC ≤ 144 := by omega
        nlinarith only [h1, hnd, hu']
  · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 4 := ⟨d1 - 4, by omega⟩
      have hu' : 11 ≤ uC + (m + 4) := by omega
      have h1 : 3 * (m + 4) ^ 2 + 6 * nd + 7 * uC ≤ 144 := by omega
      nlinarith only [h1, hnd, hu']
    · rcases (show dC = 4 ∨ 5 ≤ dC by omega) with rfl | hd5
      · omega
      · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 4 := ⟨d1 - 4, by omega⟩
        have hu' : 11 ≤ uC + (m + 4) := by omega
        have h1 : 3 * (m + 4) ^ 2 + 6 * nd + 7 * uC ≤ 153 := by omega
        nlinarith only [h1, hnd, hu']
  · by_cases hd4 : dC ≤ 4
    · omega
    · have htan := sq_pred_tangent dC 5 (by omega)
      omega

theorem both_atomic_b3_c5_20 {n k R r uC vC dC WC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hd : dC ≤ n + 1) (hI1 : R * WC + 2 * (uC * vC) + R * uC ≤ 3 * (R * R) + 3 * R)
    (h4 : 4 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 5 * (n + 1 + k) + 1)
    (huR : uC ≤ r) (hvR : vC ≤ r)
    (hsq : (dC - 1) ^ 2 + (n + 1 - dC) * 2 ≤ WC) (h3d : 3 * dC + (n + 1 - dC) * 2 ≤ WC)
    (hu2 : 2 * r < 3 * uC ∧ 5 * uC ≤ 4 * r) (_hv0 : 2 * vC ≤ r) : False := by
  have hRc : 3 * WC + 4 * vC + (2 * r + 1) ≤ 9 * (R + 1) := by
    have hpc : 2 * R * vC ≤ 3 * (uC * vC) := by
      have := Nat.mul_le_mul_right vC (show 2 * R ≤ 3 * uC by omega); nlinarith
    have hru : R * (2 * r + 1) ≤ 3 * (R * uC) := by
      have := Nat.mul_le_mul_left R (show 2 * r + 1 ≤ 3 * uC by omega); linarith
    exact Nat.le_of_mul_le_mul_left (by nlinarith only [hI1, hpc, hru]) (by omega)
  by_cases hd4 : dC ≤ 4
  · omega
  · have htan := sq_pred_tangent dC 5 (by omega)
    omega

/-- **Single-sided `b - h ≤ 3, c ≥ 5` exclusion (`n ≥ 13`).** -/
theorem both_atomic_b3_c5_arith {n k R r c uC vC dC WC qu qv : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hc5 : 5 ≤ c) (hu : 1 ≤ uC) (huR : uC ≤ R) (hvR : vC ≤ R) (hd : dC ≤ n + 1)
    (hI1 : R * WC + 2 * (uC * vC) + R * uC ≤ 3 * (R * R) + 3 * R)
    (hinc : (c - 1) * (r - uC + (r - vC) + (n + 1 - dC)) ≤ c * (n + 1 + k) + 1)
    (hcapU : (c - 1) * (r - uC + (n + 1 - dC)) ≤ c * r)
    (hlow : max ((dC - 1) ^ 2) (3 * dC) + (n + 1 - dC) * (qu + qv) ≤ WC)
    (hqu : (qu = 0 → 2 * uC ≤ r) ∧ (qu = 1 → r < 2 * uC ∧ 3 * uC ≤ 2 * r) ∧
      (qu = 2 → 2 * r < 3 * uC ∧ 5 * uC ≤ 4 * r) ∧
      (qu = 3 → 4 * r < 5 * uC ∧ 9 * uC ≤ 8 * r) ∧ (qu = 4 → 8 * r < 9 * uC))
    (hqv : (qv = 0 → 2 * vC ≤ r) ∧ (qv = 1 → r < 2 * vC ∧ 3 * vC ≤ 2 * r) ∧
      (qv = 2 → 2 * r < 3 * vC ∧ 5 * vC ≤ 4 * r) ∧
      (qv = 3 → 4 * r < 5 * vC ∧ 9 * vC ≤ 8 * r) ∧ (qv = 4 → 8 * r < 9 * vC))
    (hqu4 : qu ≤ 4) (hqv4 : qv ≤ 4) : False := by
  by_cases hq3 : 3 ≤ qu + qv
  · refine both_atomic_c5_qge_arith h13 hk3 hk4 hR hr (Or.inl rfl) hc5 hq3 hu hd
      (by simpa using hI1) hcapU hlow ?_
    intro hu0
    have hqu0 : qu = 0 := by
      by_contra hne
      rcases (show qu = 1 ∨ qu = 2 ∨ qu = 3 ∨ qu = 4 by omega) with rfl | rfl | rfl | rfl
      · have := (hqu.2.1 rfl).1; omega
      · have := (hqu.2.2.1 rfl).1; omega
      · have := (hqu.2.2.2.1 rfl).1; omega
      · have := hqu.2.2.2.2 rfl; omega
    rcases (show qv = 3 ∨ qv = 4 by omega) with rfl | rfl
    · exact (hqv.2.2.2.1 rfl).1
    · have := hqv.2.2.2.2 rfl; omega
  · have h4 := atomic_agg_mono (m := 4) (by omega) (by omega) hinc
    have hsq : (dC - 1) ^ 2 + (n + 1 - dC) * (qu + qv) ≤ WC :=
      (Nat.add_le_add_right (le_max_left _ _) _).trans hlow
    have h3d : 3 * dC + (n + 1 - dC) * (qu + qv) ≤ WC :=
      (Nat.add_le_add_right (le_max_right _ _) _).trans hlow
    have hWC_ub : WC ≤ 3 * R + 3 :=
      Nat.le_of_mul_le_mul_left (by nlinarith only [hI1] : R * WC ≤ R * (3 * R + 3)) (by omega)
    have hcases : (qu = 0 ∧ qv = 0) ∨ (qu = 0 ∧ qv = 1) ∨ (qu = 1 ∧ qv = 0) ∨
        (qu = 0 ∧ qv = 2) ∨ (qu = 2 ∧ qv = 0) ∨ (qu = 1 ∧ qv = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hu0 := hqu.1 rfl; have hv0 := hqv.1 rfl
      have hsq0 : (dC - 1) ^ 2 ≤ WC := by simpa using hsq
      rcases (show n = 13 ∨ n = 14 ∨ 15 ≤ n by omega) with rfl | rfl | h15
      · have h7 : 7 ≤ dC - 1 := by omega
        have := Nat.pow_le_pow_left h7 2; omega
      · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
        · have h8 : 8 ≤ dC - 1 := by omega
          have := Nat.pow_le_pow_left h8 2; omega
        · have h8 : 8 ≤ dC - 1 := by omega
          have := Nat.pow_le_pow_left h8 2; omega
      · obtain ⟨a, ha⟩ : ∃ a, a + k + 10 = 3 * n := ⟨3 * n - k - 10, by omega⟩
        have hsq2 : a ^ 2 ≤ 16 * (dC - 1) ^ 2 := by
          have := Nat.pow_le_pow_left (show a ≤ 4 * (dC - 1) by omega) 2; linarith
        obtain ⟨t, ht⟩ : ∃ t, n = t + 15 := ⟨n - 15, by omega⟩
        rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
          nlinarith only [hsq0, hWC_ub, hsq2, ha, ht, hR]
    · exact both_atomic_b3_c5_01 h13 hk3 hk4 hR hr hd hI1 h4 (by omega) (by omega)
        (by simpa using hsq) (hqu.1 rfl) (hqv.2.1 rfl)
    · exact both_atomic_b3_c5_10 h13 hk3 hk4 hR hr hd hI1 h4 (by omega) (by omega)
        (by simpa using hsq) (hqu.2.1 rfl) (hqv.1 rfl)
    · exact both_atomic_b3_c5_02 h13 hk3 hk4 hR hr hd hI1 h4 (by omega) (by omega)
        hsq h3d (hqu.1 rfl) (hqv.2.2.1 rfl)
    · exact both_atomic_b3_c5_20 h13 hk3 hk4 hR hr hd hI1 h4 (by omega) (by omega)
        hsq h3d (hqu.2.2.1 rfl) (hqv.1 rfl)
    · have hu1 := hqu.2.1 rfl; have hv1 := hqv.2.1 rfl
      have hlinPC : 2 * R * (uC + vC) ≤ 4 * (uC * vC) + R * R := by
        have h1 : R ≤ 2 * uC := by omega
        have h2 : R ≤ 2 * vC := by omega
        zify at h1 h2 ⊢
        nlinarith only [h1, h2]
      have hRc : 2 * WC + 2 * (uC + vC) + 2 * uC ≤ 7 * R + 6 :=
        Nat.le_of_mul_le_mul_left (by nlinarith only [hI1, hlinPC]) (by omega)
      by_cases hd4 : dC ≤ 4
      · omega
      · have htan := sq_pred_tangent dC 5 (by omega)
        omega

/-! ### `b - h = 4, c ≥ 5` subcases (`n ≥ 18`) -/

theorem both_atomic_b4_c5_01 {n k R r uC vC dC WC : ℕ}
    (h18 : 18 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hd : dC ≤ n + 1) (hI1 : R * WC + 2 * (uC * vC) + 2 * (R * uC) ≤ 4 * (R * R) + 4 * R)
    (h4 : 4 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 5 * (n + 1 + k) + 1)
    (huR : uC ≤ r) (hvR : vC ≤ r) (hsq : (dC - 1) ^ 2 + (n + 1 - dC) ≤ WC)
    (hu0 : 2 * uC ≤ r) (hv1 : r < 2 * vC ∧ 3 * vC ≤ 2 * r) : False := by
  have hRc : WC + 3 * uC ≤ 4 * (R + 1) := by
    have hpc : R * uC ≤ 2 * (uC * vC) := by
      have := Nat.mul_le_mul_left uC (show R ≤ 2 * vC by omega); nlinarith
    exact Nat.le_of_mul_le_mul_left (by nlinarith only [hI1, hpc]) (by omega)
  have hd_pos : 1 ≤ dC := by omega
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 + 1 = dC := ⟨dC - 1, by omega⟩
  obtain ⟨nd, hnd⟩ : ∃ nd, nd + d1 = n := ⟨n - d1, by omega⟩
  have hsq' : d1 ^ 2 + nd ≤ WC := by
    have h1 : dC - 1 = d1 := by omega
    have h2 : n + 1 - dC = nd := by omega
    rw [h1, h2] at hsq; exact hsq
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 18 := ⟨n - 18, by omega⟩
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
  · obtain ⟨m, hm⟩ : ∃ m, 12 * d1 = 7 * s + 83 + m := ⟨12 * d1 - (7 * s + 83), by omega⟩
    have hcomb : (12 * d1) ^ 2 + 144 * nd + 36 * (12 * uC) ≤ 576 * (s + 20) := by
      have h1 : 144 * d1 ^ 2 = (12 * d1) ^ 2 := by ring
      omega
    have hu_lb : 13 * s + 203 ≤ 12 * uC + 12 * d1 := by omega
    nlinarith only [hm, hcomb, hnd, hu_lb]
  · obtain ⟨m, hm⟩ : ∃ m, 12 * d1 = 7 * s + 78 + m := ⟨12 * d1 - (7 * s + 78), by omega⟩
    have hcomb : (12 * d1) ^ 2 + 144 * nd + 36 * (12 * uC) ≤ 576 * (s + 21) := by
      have h1 : 144 * d1 ^ 2 = (12 * d1) ^ 2 := by ring
      omega
    have hu_lb : 13 * s + 204 ≤ 12 * uC + 12 * d1 := by omega
    nlinarith only [hm, hcomb, hnd, hu_lb]

theorem both_atomic_b4_c5_10 {n k R r uC vC dC WC : ℕ}
    (h18 : 18 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hd : dC ≤ n + 1) (hI1 : R * WC + 2 * (uC * vC) + 2 * (R * uC) ≤ 4 * (R * R) + 4 * R)
    (h4 : 4 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 5 * (n + 1 + k) + 1)
    (huR : uC ≤ r) (hvR : vC ≤ r) (hsq : (dC - 1) ^ 2 + (n + 1 - dC) ≤ WC)
    (hu1 : r < 2 * uC ∧ 3 * uC ≤ 2 * r) (hv0 : 2 * vC ≤ r) : False := by
  have hRc : WC + vC + (r + 1) ≤ 4 * (R + 1) := by
    have hpc : R * vC ≤ 2 * (uC * vC) := by
      have := Nat.mul_le_mul_right vC (show R ≤ 2 * uC by omega); nlinarith
    have hru : R * (r + 1) ≤ 2 * (R * uC) := by
      have := Nat.mul_le_mul_left R (show r + 1 ≤ 2 * uC by omega); linarith
    exact Nat.le_of_mul_le_mul_left (by nlinarith only [hI1, hpc, hru]) (by omega)
  have hd_pos : 1 ≤ dC := by omega
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 + 1 = dC := ⟨dC - 1, by omega⟩
  obtain ⟨nd, hnd⟩ : ∃ nd, nd + d1 = n := ⟨n - d1, by omega⟩
  have hsq' : d1 ^ 2 + nd ≤ WC := by
    have h1 : dC - 1 = d1 := by omega
    have h2 : n + 1 - dC = nd := by omega
    rw [h1, h2] at hsq; exact hsq
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 18 := ⟨n - 18, by omega⟩
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
  · obtain ⟨m, hm⟩ : ∃ m, 12 * d1 = 7 * s + 83 + m := ⟨12 * d1 - (7 * s + 83), by omega⟩
    have hcomb : (12 * d1) ^ 2 + 144 * nd + 12 * (12 * vC) ≤ 432 * s + 8496 := by
      have h1 : 144 * d1 ^ 2 = (12 * d1) ^ 2 := by ring
      omega
    have hv_lb : 13 * s + 203 ≤ 12 * vC + 12 * d1 := by omega
    nlinarith only [hm, hcomb, hnd, hv_lb]
  · obtain ⟨m, hm⟩ : ∃ m, 12 * d1 = 7 * s + 78 + m := ⟨12 * d1 - (7 * s + 78), by omega⟩
    have hcomb : (12 * d1) ^ 2 + 144 * nd + 12 * (12 * vC) ≤ 432 * s + 8928 := by
      have h1 : 144 * d1 ^ 2 = (12 * d1) ^ 2 := by ring
      omega
    have hv_lb : 13 * s + 204 ≤ 12 * vC + 12 * d1 := by omega
    nlinarith only [hm, hcomb, hnd, hv_lb]

theorem both_atomic_b4_c5_02 {n k R r uC vC dC WC : ℕ}
    (h18 : 18 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hd : dC ≤ n + 1) (hI1 : R * WC + 2 * (uC * vC) + 2 * (R * uC) ≤ 4 * (R * R) + 4 * R)
    (h4 : 4 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 5 * (n + 1 + k) + 1)
    (huR : uC ≤ r) (hvR : vC ≤ r) (hsq : (dC - 1) ^ 2 + (n + 1 - dC) * 2 ≤ WC)
    (hu0 : 2 * uC ≤ r) (hv2 : 2 * r < 3 * vC ∧ 5 * vC ≤ 4 * r) : False := by
  have hRc : 3 * WC + 10 * uC ≤ 12 * (R + 1) := by
    have hpc : 2 * R * uC ≤ 3 * (uC * vC) := by
      have := Nat.mul_le_mul_left uC (show 2 * R ≤ 3 * vC by omega); nlinarith
    exact Nat.le_of_mul_le_mul_left (c := R) (by nlinarith only [hI1, hpc]) (by omega)
  have hd_pos : 1 ≤ dC := by omega
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 + 1 = dC := ⟨dC - 1, by omega⟩
  obtain ⟨nd, hnd⟩ : ∃ nd, nd + d1 = n := ⟨n - d1, by omega⟩
  have hsq' : d1 ^ 2 + 2 * nd ≤ WC := by
    have h1 : dC - 1 = d1 := by omega
    have h2 : n + 1 - dC = nd := by omega
    rw [h1, h2] at hsq; linarith
  rcases (show n = 18 ∨ n = 19 ∨ n = 20 ∨ 21 ≤ n by omega) with rfl | rfl | rfl | h21
  · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 5 := ⟨d1 - 5, by omega⟩
      have hu' : 15 ≤ uC + (m + 5) := by omega
      have h1 : 3 * (m + 5) ^ 2 + 6 * nd + 10 * uC ≤ 240 := by omega
      nlinarith only [h1, hnd, hu']
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 5 := ⟨d1 - 5, by omega⟩
      have hu' : 15 ≤ uC + (m + 5) := by omega
      have h1 : 3 * (m + 5) ^ 2 + 6 * nd + 10 * uC ≤ 252 := by omega
      nlinarith only [h1, hnd, hu']
  · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 6 := ⟨d1 - 6, by omega⟩
      have hu' : 16 ≤ uC + (m + 6) := by omega
      have h1 : 3 * (m + 6) ^ 2 + 6 * nd + 10 * uC ≤ 252 := by omega
      nlinarith only [h1, hnd, hu']
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 5 := ⟨d1 - 5, by omega⟩
      have hu' : 16 ≤ uC + (m + 5) := by omega
      have h1 : 3 * (m + 5) ^ 2 + 6 * nd + 10 * uC ≤ 264 := by omega
      nlinarith only [h1, hnd, hu']
  · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 6 := ⟨d1 - 6, by omega⟩
      have hu' : 17 ≤ uC + (m + 6) := by omega
      have h1 : 3 * (m + 6) ^ 2 + 6 * nd + 10 * uC ≤ 264 := by omega
      nlinarith only [h1, hnd, hu']
    · obtain ⟨m, rfl⟩ : ∃ m, d1 = m + 6 := ⟨d1 - 6, by omega⟩
      have hu' : 17 ≤ uC + (m + 6) := by omega
      have h1 : 3 * (m + 6) ^ 2 + 6 * nd + 10 * uC ≤ 276 := by omega
      nlinarith only [h1, hnd, hu']
  · obtain ⟨s, rfl⟩ : ∃ s, n = s + 21 := ⟨n - 21, by omega⟩
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · obtain ⟨m, hm⟩ : ∃ m, 20 * d1 = 9 * s + 112 + m := ⟨20 * d1 - (9 * s + 112), by omega⟩
      have hcomb : 3 * (20 * d1) ^ 2 + 2400 * nd + 200 * (20 * uC) ≤ 4800 * (s + 23) := by
        have h1 : 400 * d1 ^ 2 = (20 * d1) ^ 2 := by ring
        omega
      have hu_lb : 19 * s + 342 ≤ 20 * uC + 20 * d1 := by omega
      nlinarith only [hm, hcomb, hnd, hu_lb]
    · obtain ⟨m, hm⟩ : ∃ m, 20 * d1 = 9 * s + 101 + m := ⟨20 * d1 - (9 * s + 101), by omega⟩
      have hcomb : 3 * (20 * d1) ^ 2 + 2400 * nd + 200 * (20 * uC) ≤ 4800 * (s + 24) := by
        have h1 : 400 * d1 ^ 2 = (20 * d1) ^ 2 := by ring
        omega
      have hu_lb : 19 * s + 341 ≤ 20 * uC + 20 * d1 := by omega
      nlinarith only [hm, hcomb, hnd, hu_lb]

theorem both_atomic_b4_c5_03 {n k R r uC vC dC WC : ℕ}
    (h18 : 18 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hd : dC ≤ n + 1) (hI1 : R * WC + 2 * (uC * vC) + 2 * (R * uC) ≤ 4 * (R * R) + 4 * R)
    (h4u : 4 * (r - uC + (n + 1 - dC)) ≤ 5 * r) (huR : uC ≤ r)
    (hsq : (dC - 1) ^ 2 + (n + 1 - dC) * 3 ≤ WC) (h3d : 3 * dC + (n + 1 - dC) * 3 ≤ WC)
    (hv3 : 4 * r < 5 * vC) : False := by
  have hRc : 5 * WC + 18 * uC ≤ 20 * (R + 1) := by
    have hpc : 4 * R * uC ≤ 5 * (uC * vC) := by
      have := Nat.mul_le_mul_left uC (show 4 * R ≤ 5 * vC by omega); nlinarith
    exact Nat.le_of_mul_le_mul_left (c := R) (by nlinarith only [hI1, hpc]) (by omega)
  by_cases hd5 : dC ≤ 5
  · omega
  · have htan := sq_pred_tangent dC 6 (by omega)
    omega

theorem both_atomic_b4_c5_11 {n k R r uC vC dC WC : ℕ}
    (h18 : 18 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hd : dC ≤ n + 1) (hI1 : R * WC + 2 * (uC * vC) + 2 * (R * uC) ≤ 4 * (R * R) + 4 * R)
    (h4 : 4 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 5 * (n + 1 + k) + 1)
    (huR : uC ≤ r) (hvR : vC ≤ r)
    (hsq : (dC - 1) ^ 2 + (n + 1 - dC) * 2 ≤ WC) (h3d : 3 * dC + (n + 1 - dC) * 2 ≤ WC)
    (hu1 : r < 2 * uC ∧ 3 * uC ≤ 2 * r) (hv1 : r < 2 * vC ∧ 3 * vC ≤ 2 * r) : False := by
  have hlinPC : 2 * R * (uC + vC) ≤ 4 * (uC * vC) + R * R := by
    have h1 : R ≤ 2 * uC := by omega
    have h2 : R ≤ 2 * vC := by omega
    zify at h1 h2 ⊢
    nlinarith only [h1, h2]
  have hRc : 2 * WC + 2 * (uC + vC) + 4 * uC ≤ 9 * R + 8 :=
    Nat.le_of_mul_le_mul_left (by nlinarith only [hI1, hlinPC]) (by omega)
  by_cases hd4 : dC ≤ 4
  · omega
  · have htan := sq_pred_tangent dC 5 (by omega)
    omega

theorem both_atomic_b4_c5_20 {n k R r uC vC dC WC : ℕ}
    (h18 : 18 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hd : dC ≤ n + 1) (hI1 : R * WC + 2 * (uC * vC) + 2 * (R * uC) ≤ 4 * (R * R) + 4 * R)
    (h4 : 4 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 5 * (n + 1 + k) + 1)
    (huR : uC ≤ r) (hvR : vC ≤ r)
    (hsq : (dC - 1) ^ 2 + (n + 1 - dC) * 2 ≤ WC) (h3d : 3 * dC + (n + 1 - dC) * 2 ≤ WC)
    (hu2 : 2 * r < 3 * uC ∧ 5 * uC ≤ 4 * r) (_hv0 : 2 * vC ≤ r) : False := by
  have hRc : 3 * WC + 4 * vC + 2 * (2 * r + 1) ≤ 12 * (R + 1) := by
    have hpc : 2 * R * vC ≤ 3 * (uC * vC) := by
      have := Nat.mul_le_mul_right vC (show 2 * R ≤ 3 * uC by omega); nlinarith
    have hru : R * (2 * r + 1) ≤ 3 * (R * uC) := by
      have := Nat.mul_le_mul_left R (show 2 * r + 1 ≤ 3 * uC by omega); linarith
    exact Nat.le_of_mul_le_mul_left (by nlinarith only [hI1, hpc, hru]) (by omega)
  by_cases hd4 : dC ≤ 4
  · omega
  · have htan := sq_pred_tangent dC 5 (by omega)
    omega

/-- **Single-sided `b - h = 4, c ≥ 5` exclusion (`n ≥ 18`).** -/
theorem both_atomic_b4_c5_arith {n k R r c uC vC dC WC qu qv : ℕ}
    (h18 : 18 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hc5 : 5 ≤ c) (hu : 1 ≤ uC) (huR : uC ≤ R) (hvR : vC ≤ R) (hd : dC ≤ n + 1)
    (hI1 : R * WC + 2 * (uC * vC) + 2 * (R * uC) ≤ 4 * (R * R) + 4 * R)
    (hinc : (c - 1) * (r - uC + (r - vC) + (n + 1 - dC)) ≤ c * (n + 1 + k) + 1)
    (hcapU : (c - 1) * (r - uC + (n + 1 - dC)) ≤ c * r)
    (hlow : max ((dC - 1) ^ 2) (3 * dC) + (n + 1 - dC) * (qu + qv) ≤ WC)
    (hqu : (qu = 0 → 2 * uC ≤ r) ∧ (qu = 1 → r < 2 * uC ∧ 3 * uC ≤ 2 * r) ∧
      (qu = 2 → 2 * r < 3 * uC ∧ 5 * uC ≤ 4 * r) ∧
      (qu = 3 → 4 * r < 5 * uC ∧ 9 * uC ≤ 8 * r) ∧ (qu = 4 → 8 * r < 9 * uC))
    (hqv : (qv = 0 → 2 * vC ≤ r) ∧ (qv = 1 → r < 2 * vC ∧ 3 * vC ≤ 2 * r) ∧
      (qv = 2 → 2 * r < 3 * vC ∧ 5 * vC ≤ 4 * r) ∧
      (qv = 3 → 4 * r < 5 * vC ∧ 9 * vC ≤ 8 * r) ∧ (qv = 4 → 8 * r < 9 * vC))
    (hqu4 : qu ≤ 4) (hqv4 : qv ≤ 4) : False := by
  by_cases hq4 : 4 ≤ qu + qv
  · refine both_atomic_c5_qge_arith (by omega) hk3 hk4 hR hr (Or.inr ⟨rfl, h18⟩) hc5 hq4 hu hd
      (by simpa using hI1) hcapU hlow ?_
    intro hu0
    have hqu0 : qu = 0 := by
      by_contra hne
      rcases (show qu = 1 ∨ qu = 2 ∨ qu = 3 ∨ qu = 4 by omega) with rfl | rfl | rfl | rfl
      · have := (hqu.2.1 rfl).1; omega
      · have := (hqu.2.2.1 rfl).1; omega
      · have := (hqu.2.2.2.1 rfl).1; omega
      · have := hqu.2.2.2.2 rfl; omega
    have hqv4' : qv = 4 := by omega
    have := hqv.2.2.2.2 hqv4'; omega
  · have h4 := atomic_agg_mono (m := 4) (by omega) (by omega) hinc
    have h4u := atomic_two_mono (m := 4) (by omega) (by omega) hcapU
    have hsq : (dC - 1) ^ 2 + (n + 1 - dC) * (qu + qv) ≤ WC :=
      (Nat.add_le_add_right (le_max_left _ _) _).trans hlow
    have h3d : 3 * dC + (n + 1 - dC) * (qu + qv) ≤ WC :=
      (Nat.add_le_add_right (le_max_right _ _) _).trans hlow
    have hWC_ub : WC ≤ 4 * R + 4 :=
      Nat.le_of_mul_le_mul_left (by nlinarith only [hI1] : R * WC ≤ R * (4 * R + 4)) (by omega)
    have hcases : (qu = 0 ∧ qv = 0) ∨ (qu = 0 ∧ qv = 1) ∨ (qu = 1 ∧ qv = 0) ∨
        (qu = 0 ∧ qv = 2) ∨ (qu = 2 ∧ qv = 0) ∨ (qu = 1 ∧ qv = 1) ∨
        (qu = 0 ∧ qv = 3) ∨ (qu = 3 ∧ qv = 0) ∨ (qu = 1 ∧ qv = 2) ∨ (qu = 2 ∧ qv = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hu0 := hqu.1 rfl; have hv0 := hqv.1 rfl
      have hsq0 : (dC - 1) ^ 2 ≤ WC := by simpa using hsq
      obtain ⟨a, ha⟩ : ∃ a, a + k + 10 = 3 * n := ⟨3 * n - k - 10, by omega⟩
      have hsq2 : a ^ 2 ≤ 16 * (dC - 1) ^ 2 := by
        have := Nat.pow_le_pow_left (show a ≤ 4 * (dC - 1) by omega) 2; linarith
      obtain ⟨s, hs⟩ : ∃ s, n = s + 18 := ⟨n - 18, by omega⟩
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        nlinarith only [hsq0, hWC_ub, hsq2, ha, hs, hR]
    · exact both_atomic_b4_c5_01 h18 hk3 hk4 hR hr hd hI1 h4 (by omega) (by omega)
        (by simpa using hsq) (hqu.1 rfl) (hqv.2.1 rfl)
    · exact both_atomic_b4_c5_10 h18 hk3 hk4 hR hr hd hI1 h4 (by omega) (by omega)
        (by simpa using hsq) (hqu.2.1 rfl) (hqv.1 rfl)
    · exact both_atomic_b4_c5_02 h18 hk3 hk4 hR hr hd hI1 h4 (by omega) (by omega)
        hsq (hqu.1 rfl) (hqv.2.2.1 rfl)
    · exact both_atomic_b4_c5_20 h18 hk3 hk4 hR hr hd hI1 h4 (by omega) (by omega)
        hsq h3d (hqu.2.2.1 rfl) (hqv.1 rfl)
    · exact both_atomic_b4_c5_11 h18 hk3 hk4 hR hr hd hI1 h4 (by omega) (by omega)
        hsq h3d (hqu.2.1 rfl) (hqv.2.1 rfl)
    · exact both_atomic_b4_c5_03 h18 hk3 hk4 hR hr hd hI1 h4u (by omega)
        hsq h3d (hqv.2.2.2.1 rfl).1
    · have hu3 := (hqu.2.2.2.1 rfl).1
      have hRu : R * (4 * r + 1) ≤ 5 * (R * uC) := by
        have := Nat.mul_le_mul_left R (show 4 * r + 1 ≤ 5 * uC by omega); linarith
      have hm3 := Nat.mul_le_mul_left R (show 3 * (n + 1) ≤ WC by omega)
      have h1 : 5 * (3 * (n + 1)) + 2 * (4 * r + 1) ≤ 20 * (R + 1) :=
        Nat.le_of_mul_le_mul_left (by nlinarith only [hI1, hRu, hm3]) (by omega)
      omega
    · have hu1 := (hqu.2.1 rfl).1; have hv2 := (hqv.2.2.1 rfl).1
      have h6PC : (r + 1) * (2 * r + 1) ≤ 6 * (uC * vC) := by
        have := Nat.mul_le_mul (show r + 1 ≤ 2 * uC by omega) (show 2 * r + 1 ≤ 3 * vC by omega)
        linarith
      have hRu : R * (r + 1) ≤ 2 * (R * uC) := by
        have := Nat.mul_le_mul_left R (show r + 1 ≤ 2 * uC by omega); linarith
      have hm3 := Nat.mul_le_mul_left R (show 3 * (n + 1) ≤ WC by omega)
      have h1 : 3 * R * (3 * (n + 1)) + (r + 1) * (2 * r + 1) + 3 * R * (r + 1) ≤
          12 * (R * R) + 12 * R := by nlinarith only [hI1, h6PC, hRu, hm3]
      zify at h18 hk3 hk4 hR hr h1
      nlinarith only [h18, hk3, hk4, hR, hr, h1]
    · have hu2 := (hqu.2.2.1 rfl).1; have hv1 := (hqv.2.1 rfl).1
      have h6PC : (2 * r + 1) * (r + 1) ≤ 6 * (uC * vC) := by
        have := Nat.mul_le_mul (show 2 * r + 1 ≤ 3 * uC by omega) (show r + 1 ≤ 2 * vC by omega)
        linarith
      have hRu : R * (2 * r + 1) ≤ 3 * (R * uC) := by
        have := Nat.mul_le_mul_left R (show 2 * r + 1 ≤ 3 * uC by omega); linarith
      have hm3 := Nat.mul_le_mul_left R (show 3 * (n + 1) ≤ WC by omega)
      have h1 : 3 * R * (3 * (n + 1)) + (2 * r + 1) * (r + 1) + 2 * R * (2 * r + 1) ≤
          12 * (R * R) + 12 * R := by nlinarith only [hI1, h6PC, hRu, hm3]
      zify at h18 hk3 hk4 hR hr h1
      nlinarith only [h18, hk3, hk4, hR, hr, h1]

end FranklHeightSix
