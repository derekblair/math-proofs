import MathProofs.FranklHeightSix.Band.Incomparable.BothAtomicSmallBScalar

/-!
# Incomparable both-atomic exclusion: `(b, c) = (3, 4)` and `(4, 4)` scalar arithmetic

Pure natural-number arithmetic refuting incomparable both-atomic `TwoZero` pairs in bands
`k = 3, 4` for all `n ≥ 13` when `(b, c) ∈ {(3, 4), (4, 4)}` (WLOG X-sides disjoint
`u_B + u_C ≤ R`).
-/

namespace FranklHeightSix

/-! ### Helper quadratic lower bounds for `max ((d - 1) ^ 2) (3 * d)` -/

private theorem max_sq_three_sub_le (d : ℕ) :
    (6 * d ≤ max ((d - 1) ^ 2) (3 * d) + 14) ∧
    (5 * d ≤ max ((d - 1) ^ 2) (3 * d) + 9) ∧
    (4 * d ≤ max ((d - 1) ^ 2) (3 * d) + 4) ∧
    (3 * d ≤ max ((d - 1) ^ 2) (3 * d)) := by
  have h1 := le_max_left ((d - 1) ^ 2) (3 * d)
  have h2 := le_max_right ((d - 1) ^ 2) (3 * d)
  have ht5 := sq_pred_tangent d 5 (by omega)
  refine ⟨?_, ?_, ?_, h2⟩
  · by_cases h5 : 5 ≤ d <;> omega
  · by_cases h5 : 5 ≤ d <;> omega
  · by_cases h5 : 5 ≤ d <;> omega

/-! ### `(b, c) = (3, 4)` exclusion (`n ≥ 13`) -/

private theorem b3_c4_02_force_qB3 {n k R r uC vC dC WC PB : ℕ}
    (hk : (k = 3 ∧ n = 13) ∨ (k = 4 ∧ 13 ≤ n ∧ n ≤ 18))
    (hR : R + 2 = n + k) (hr : r + 1 = n + k) (huR : uC ≤ r) (hvR : vC ≤ r) (hd : dC ≤ n + 1)
    (hRc : 3 * WC + 7 * uC ≤ 9 * (R + 1)) (hWC_ub : WC ≤ 12 * k - 5)
    (hPB_lb : R * (3 * WC) + R * (12 * n + 5) ≤ 6 * PB + 12 * (R * R) + 30 * R)
    (h3C : 3 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 4 * (n + 1 + k) + 1)
    (hsq : (dC - 1) ^ 2 + (n + 1 - dC) * 2 ≤ WC) (h3d : 3 * dC + (n + 1 - dC) * 2 ≤ WC)
    (hu0 : 2 * uC ≤ r) (hv2 : 2 * r < 3 * vC ∧ 5 * vC ≤ 4 * r) :
    4 * r * (R - uC) < 5 * PB := by
  have htan5 := sq_pred_tangent dC 5 (by omega)
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, h13, h18⟩
  · have hR' : R = 14 := by omega
    have hr' : r = 15 := by omega
    rw [hR'] at hPB_lb hRc ⊢; rw [hr'] at h3C hu0 hv2 huR hvR ⊢
    omega
  · rcases (show n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
    · have hR' : R = 15 := by omega
      have hr' : r = 16 := by omega
      rw [hR'] at hPB_lb hRc ⊢; rw [hr'] at h3C hu0 hv2 huR hvR ⊢
      by_cases hd5 : 5 ≤ dC <;> omega
    · have hR' : R = 16 := by omega
      have hr' : r = 17 := by omega
      rw [hR'] at hPB_lb hRc ⊢; rw [hr'] at h3C hu0 hv2 huR hvR ⊢
      omega
    · have hR' : R = 17 := by omega
      have hr' : r = 18 := by omega
      rw [hR'] at hPB_lb hRc ⊢; rw [hr'] at h3C hu0 hv2 huR hvR ⊢
      omega
    · have hR' : R = 18 := by omega
      have hr' : r = 19 := by omega
      rw [hR'] at hPB_lb hRc ⊢; rw [hr'] at h3C hu0 hv2 huR hvR ⊢
      omega
    · have hR' : R = 19 := by omega
      have hr' : r = 20 := by omega
      rw [hR'] at hPB_lb hRc ⊢; rw [hr'] at h3C hu0 hv2 huR hvR ⊢
      omega
    · have hR' : R = 20 := by omega
      have hr' : r = 21 := by omega
      rw [hR'] at hPB_lb hRc ⊢; rw [hr'] at h3C hu0 hv2 huR hvR ⊢
      omega

private theorem b3_c4_01_absurd {n k R r h uB vB uC vC WB : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hh1 : h ≤ 1) (hX : uB + uC ≤ R)
    (hV : R * (12 * n + 5) ≤ 3 * (uB * vB) + 6 * (uC * vC) + 6 * (R * R) + 21 * R)
    (hV_uC : R * (12 * n + 5) + 3 * (R * uC) ≤ 6 * (uC * vC) + 9 * (R * R) + 21 * R)
    (hWB : R * WB + 2 * (uB * vB + uC * vC) ≤ (4 - h) * (uC * vC) + 2 * (R * R) + (4 - h) * R)
    (hu0 : 2 * uC ≤ r) (hv1 : r < 2 * vC ∧ 3 * vC ≤ 2 * r)
    (hWB_q3 : 4 * r < 5 * vB → 3 * (n + 1) ≤ WB) : False := by
  have hpc_ub : 3 * (uC * vC) ≤ 2 * r * uC := by
    have := Nat.mul_le_mul_left uC hv1.2; nlinarith only [this]
  rcases (show (k = 4 ∧ 13 ≤ n ∧ n ≤ 15) ∨ k = 3 ∨ (k = 4 ∧ 16 ≤ n) by omega) with
      ⟨rfl, _, h15⟩ | rfl | ⟨rfl, h16⟩
  · have hPB_q3 : 4 * r * (R - uC) < 5 * (uB * vB) := by
      rcases (show n = 13 ∨ n = 14 ∨ n = 15 by omega) with rfl | rfl | rfl
      · have hR' : R = 15 := by omega
        have hr' : r = 16 := by omega
        have hPC : uC * vC ≤ uC * 10 := Nat.mul_le_mul_left uC (show vC ≤ 10 by omega)
        rw [hR'] at hV ⊢; rw [hr'] at hu0 hv1 ⊢; omega
      · have hR' : R = 16 := by omega
        have hr' : r = 17 := by omega
        have hPC : uC * vC ≤ uC * 11 := Nat.mul_le_mul_left uC (show vC ≤ 11 by omega)
        rw [hR'] at hV ⊢; rw [hr'] at hu0 hv1 ⊢; omega
      · have hR' : R = 17 := by omega
        have hr' : r = 18 := by omega
        have hPC : uC * vC ≤ uC * 12 := Nat.mul_le_mul_left uC (show vC ≤ 12 by omega)
        rw [hR'] at hV ⊢; rw [hr'] at hu0 hv1 ⊢; omega
    have hvB3 : 4 * r < 5 * vB := by
      by_contra hle
      have h1 : 5 * (uB * vB) ≤ 4 * r * uB := by
        have := Nat.mul_le_mul_left uB (show 5 * vB ≤ 4 * r by omega); nlinarith only [this]
      have h2 : 4 * r * uB ≤ 4 * r * (R - uC) := Nat.mul_le_mul_left (4 * r) (by omega)
      omega
    have hWB3 := hWB_q3 hvB3
    have hWB' : R * WB + 2 * (uB * vB) ≤ 2 * (uC * vC) + 2 * (R * R) + 4 * R := by
      have h1 : (4 - h) * (uC * vC) ≤ 4 * (uC * vC) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (4 - h) * R ≤ 4 * R := Nat.mul_le_mul_right _ (by omega)
      linarith only [hWB, h1, h2]
    have hPC3 : 3 * (uC * vC) ≤ r * r := by
      have := Nat.mul_le_mul (show 2 * uC ≤ r by omega) (show 3 * vC ≤ 2 * r by omega)
      linarith
    have hcomb : 3 * (R * (3 * (n + 1))) + 2 * (R * (12 * n + 5)) ≤
        18 * (uC * vC) + 18 * (R * R) + 54 * R := by
      have hm := Nat.mul_le_mul_left R hWB3
      linarith only [hWB', hV, hm]
    zify at h13 hR hr hcomb hPC3
    nlinarith only [h13, hR, hr, hcomb, hPC3]
  · have h1 : 2 * (R * (12 * n + 5)) + 6 * (R * uC) ≤ 8 * (r * uC) + 18 * (R * R) + 42 * R := by
      linarith only [hV_uC, hpc_ub]
    have h2 : 2 * (R * (12 * n + 5)) ≤ (R + 4) * r + 18 * (R * R) + 42 * R := by
      have hsub : 8 * (r * uC) = 6 * (R * uC) + (2 * R + 8) * uC := by
        have : r = R + 1 := by omega
        rw [this]; ring
      have h3 : (2 * R + 8) * uC ≤ (R + 4) * r := by
        have := Nat.mul_le_mul_left (R + 4) hu0; linarith
      omega
    zify at h13 hR hr h2; nlinarith only [h13, hR, hr, h2]
  · have h1 : 2 * (R * (12 * n + 5)) + 6 * (R * uC) ≤ 8 * (r * uC) + 18 * (R * R) + 42 * R := by
      linarith only [hV_uC, hpc_ub]
    have h2 : 2 * (R * (12 * n + 5)) ≤ (R + 4) * r + 18 * (R * R) + 42 * R := by
      have hsub : 8 * (r * uC) = 6 * (R * uC) + (2 * R + 8) * uC := by
        have : r = R + 1 := by omega
        rw [this]; ring
      have h3 : (2 * R + 8) * uC ≤ (R + 4) * r := by
        have := Nat.mul_le_mul_left (R + 4) hu0; linarith
      omega
    zify at h16 hR hr h2; nlinarith only [h16, hR, hr, h2]

private theorem b3_c4_02_absurd {n k R r h uB vB uC vC dC WB WC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hh1 : h ≤ 1) (huCR : uC ≤ R) (hvCR : vC ≤ R) (hX : uB + uC ≤ R) (hdC : dC ≤ n + 1)
    (hV : R * (12 * n + 5) ≤ 3 * (uB * vB) + 6 * (uC * vC) + 6 * (R * R) + 21 * R)
    (hV_uC : R * (12 * n + 5) + 3 * (R * uC) ≤ 6 * (uC * vC) + 9 * (R * R) + 21 * R)
    (hWB : R * WB + 2 * (uB * vB + uC * vC) ≤ (4 - h) * (uC * vC) + 2 * (R * R) + (4 - h) * R)
    (hWC : R * WC + 2 * (uB * vB + uC * vC) ≤ (3 - h) * (uB * vB) + 2 * (R * R) + (3 - h) * R)
    (hWC_uC : R * WC + 2 * (uC * vC) + R * uC ≤ 3 * (R * R) + 3 * R)
    (hWC_ub : WC ≤ 12 * k - 5)
    (h3C : 3 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 4 * (n + 1 + k) + 1)
    (h2Cu : 3 * (r - uC + (n + 1 - dC)) ≤ 4 * r)
    (hsq : (dC - 1) ^ 2 + (n + 1 - dC) * 2 ≤ WC) (h3d : 3 * dC + (n + 1 - dC) * 2 ≤ WC)
    (hu0 : 2 * uC ≤ r) (hv2 : 2 * r < 3 * vC ∧ 5 * vC ≤ 4 * r)
    (hWB_q3 : 4 * r < 5 * vB → 3 * (n + 1) ≤ WB) : False := by
  have hpc_ub : 5 * (uC * vC) ≤ 4 * r * uC := by
    have := Nat.mul_le_mul_left uC hv2.2; nlinarith only [this]
  rcases (show ((k = 3 ∧ n = 13) ∨ (k = 4 ∧ 13 ≤ n ∧ n ≤ 18)) ∨
      (k = 3 ∧ 14 ≤ n) ∨ (k = 4 ∧ 19 ≤ n) by omega) with hfin | ⟨rfl, h14⟩ | ⟨rfl, h19⟩
  · have hRc : 3 * WC + 7 * uC ≤ 9 * (R + 1) := by
      have hpc : 2 * R * uC ≤ 3 * (uC * vC) := by
        have := Nat.mul_le_mul_left uC (show 2 * R ≤ 3 * vC by omega); nlinarith only [this]
      exact Nat.le_of_mul_le_mul_left (c := R) (by linarith only [hWC_uC, hpc]) (by omega)
    have hPB_lb : R * (3 * WC) + R * (12 * n + 5) ≤ 6 * (uB * vB) + 12 * (R * R) + 30 * R := by
      have h1 : (3 - h) * (uB * vB) ≤ 3 * (uB * vB) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (3 - h) * R ≤ 3 * R := Nat.mul_le_mul_right _ (by omega)
      linarith only [hWC, hV, h1, h2]
    have hPB_q3 := b3_c4_02_force_qB3 hfin hR hr (by omega) (by omega) hdC hRc hWC_ub
      hPB_lb h3C hsq h3d hu0 hv2
    have hvB3 : 4 * r < 5 * vB := by
      by_contra hle
      have h1 : 5 * (uB * vB) ≤ 4 * r * uB := by
        have := Nat.mul_le_mul_left uB (show 5 * vB ≤ 4 * r by omega); nlinarith only [this]
      have h2 : 4 * r * uB ≤ 4 * r * (R - uC) := Nat.mul_le_mul_left (4 * r) (by omega)
      omega
    have hWB3 := hWB_q3 hvB3
    have hWC2 : 2 * (n + 1) ≤ WC := by omega
    have hcomb : R * (WB + 2 * WC) + 2 * (uC * vC) ≤ 6 * (R * R) + 10 * R := by
      have h1 : (4 - h) * (uC * vC) ≤ 4 * (uC * vC) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (4 - h) * R ≤ 4 * R := Nat.mul_le_mul_right _ (by omega)
      have h3 : (3 - h) * (uB * vB) ≤ 3 * (uB * vB) := Nat.mul_le_mul_right _ (by omega)
      have h4 : (3 - h) * R ≤ 3 * R := Nat.mul_le_mul_right _ (by omega)
      linarith only [hWB, hWC, h1, h2, h3, h4]
    have hPC_lb : 16 ≤ uC * vC := by
      have hv10 : 10 ≤ vC := by omega
      have hu2 : 2 ≤ uC := by
        by_cases hd6 : dC ≤ 6
        · omega
        · have htan := sq_pred_tangent dC 6 (by omega); omega
      have := Nat.mul_le_mul hu2 hv10; linarith
    have hm := Nat.mul_le_mul_left R (show 7 * (n + 1) ≤ WB + 2 * WC by omega)
    have hfinal : R * (7 * (n + 1)) + 32 ≤ 6 * (R * R) + 10 * R := by
      linarith only [hcomb, hPC_lb, hm]
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      · zify at h13 hR hfinal; nlinarith only [h13, hR, hfinal]
  · have h1 : 10 * (R * (12 * n + 5)) + 30 * (R * uC) ≤
        48 * (r * uC) + 90 * (R * R) + 210 * R := by linarith only [hV_uC, hpc_ub]
    have h2 : 10 * (R * (12 * n + 5)) ≤ (9 * R + 24) * r + 90 * (R * R) + 210 * R := by
      have hsub : 48 * (r * uC) = 30 * (R * uC) + (18 * R + 48) * uC := by
        have : r = R + 1 := by omega
        rw [this]; ring
      have h3 : (18 * R + 48) * uC ≤ (9 * R + 24) * r := by
        have := Nat.mul_le_mul_left (9 * R + 24) hu0; linarith
      omega
    zify at h14 hR hr h2; nlinarith only [h14, hR, hr, h2]
  · have h1 : 10 * (R * (12 * n + 5)) + 30 * (R * uC) ≤
        48 * (r * uC) + 90 * (R * R) + 210 * R := by linarith only [hV_uC, hpc_ub]
    have h2 : 10 * (R * (12 * n + 5)) ≤ (9 * R + 24) * r + 90 * (R * R) + 210 * R := by
      have hsub : 48 * (r * uC) = 30 * (R * uC) + (18 * R + 48) * uC := by
        have : r = R + 1 := by omega
        rw [this]; ring
      have h3 : (18 * R + 48) * uC ≤ (9 * R + 24) * r := by
        have := Nat.mul_le_mul_left (9 * R + 24) hu0; linarith
      omega
    zify at h19 hR hr h2; nlinarith only [h19, hR, hr, h2]

/-- **Exclusion for `(b, c) = (3, 4)` (`n ≥ 13`, `k ∈ {3, 4}`, `h ≤ 1`).** -/
theorem both_atomic_b3_c4_arith {n k R r h uB vB uC vC dC WB WC quC qvC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hh1 : h ≤ 1) (huB : 1 ≤ uB) (_hvB : 1 ≤ vB) (huC : 1 ≤ uC) (_hvC : 1 ≤ vC)
    (_huBR : uB ≤ R) (hvBR : vB ≤ R) (huCR : uC ≤ R) (hvCR : vC ≤ R)
    (hX : uB + uC ≤ R) (hdC : dC ≤ n + 1)
    (hV : R * (12 * n + 5) ≤ 3 * (uB * vB) + 6 * (uC * vC) + 6 * (R * R) + 21 * R)
    (hWB : R * WB + 2 * (uB * vB + uC * vC) ≤ (4 - h) * (uC * vC) + 2 * (R * R) + (4 - h) * R)
    (hWC : R * WC + 2 * (uB * vB + uC * vC) ≤ (3 - h) * (uB * vB) + 2 * (R * R) + (3 - h) * R)
    (hPK : uB * vB + uC * vC ≤ R * R)
    (h3C : 3 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 4 * (n + 1 + k) + 1)
    (h2Cu : 3 * (r - uC + (n + 1 - dC)) ≤ 4 * r)
    (hlowC : max ((dC - 1) ^ 2) (3 * dC) + (n + 1 - dC) * (quC + qvC) ≤ WC)
    (hquC : (quC = 0 → 2 * uC ≤ r) ∧ (quC = 1 → r < 2 * uC ∧ 3 * uC ≤ 2 * r) ∧
      (quC = 2 → 2 * r < 3 * uC ∧ 5 * uC ≤ 4 * r) ∧
      (quC = 3 → 4 * r < 5 * uC ∧ 9 * uC ≤ 8 * r) ∧ (quC = 4 → 8 * r < 9 * uC))
    (hqvC : (qvC = 0 → 2 * vC ≤ r) ∧ (qvC = 1 → r < 2 * vC ∧ 3 * vC ≤ 2 * r) ∧
      (qvC = 2 → 2 * r < 3 * vC ∧ 5 * vC ≤ 4 * r) ∧
      (qvC = 3 → 4 * r < 5 * vC ∧ 9 * vC ≤ 8 * r) ∧ (qvC = 4 → 8 * r < 9 * vC))
    (hquC4 : quC ≤ 4) (hqvC4 : qvC ≤ 4)
    (hWB_q3 : 4 * r < 5 * vB → 3 * (n + 1) ≤ WB) : False := by
  have hPB_uC : uB * vB + R * uC ≤ R * R := by
    have h1 : uB * vB ≤ (R - uC) * R := Nat.mul_le_mul (by omega) hvBR
    have h2 : (R - uC) * R + R * uC = R * R := by
      rw [mul_comm R uC, ← Nat.add_mul, Nat.sub_add_cancel huCR]
    omega
  have hWC_3 : R * WC + 3 * (uC * vC) ≤ 3 * (R * R) + 3 * R := by
    have h1 : (3 - h) * (uB * vB) ≤ 3 * (uB * vB) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (3 - h) * R ≤ 3 * R := Nat.mul_le_mul_right _ (by omega)
    linarith only [hWC, hPK, h1, h2]
  have hWC_uC : R * WC + 2 * (uC * vC) + R * uC ≤ 3 * (R * R) + 3 * R := by
    have h1 : (3 - h) * (uB * vB) ≤ 3 * (uB * vB) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (3 - h) * R ≤ 3 * R := Nat.mul_le_mul_right _ (by omega)
    linarith only [hWC, hPB_uC, h1, h2]
  have hWC_ub : WC ≤ 12 * k - 5 := by
    have h1 : R * (WC + 12 * n + 5) ≤ R * (12 * R + 24) := by
      linarith only [hWC_3, hV, hPK]
    have h2 := Nat.le_of_mul_le_mul_left (c := R) h1 (by omega)
    omega
  have hV_uC : R * (12 * n + 5) + 3 * (R * uC) ≤ 6 * (uC * vC) + 9 * (R * R) + 21 * R := by
    linarith only [hV, hPB_uC]
  by_cases hqv0 : qvC = 0
  · have hv0 := hqvC.1 hqv0
    have hpc : 6 * (uC * vC) ≤ 3 * r * uC := by
      have := Nat.mul_le_mul_left uC hv0; nlinarith only [this]
    have h1 : R * (12 * n + 5) ≤ 9 * (R * R) + 21 * R + 3 * uC := by
      have hsub : 3 * r * uC = 3 * (R * uC) + 3 * uC := by
        have : r = R + 1 := by omega
        rw [this]; ring
      omega
    have h2 : R * (12 * n + 5) ≤ R * (9 * R + 24) := by
      have : 3 * uC ≤ 3 * R := by omega
      linarith only [h1, this]
    have h3 := Nat.le_of_mul_le_mul_left (c := R) h2 (by omega)
    omega
  by_cases hq3 : 3 ≤ quC + qvC
  · have h3D : 3 * (n + 1) ≤ WC := by
      have h1 := (Nat.add_le_add_right (le_max_right _ _) _).trans hlowC
      have h2 := Nat.mul_le_mul_left (n + 1 - dC) hq3
      clear hV hWB hWC hPK h3C h2Cu hlowC hquC hqvC hPB_uC hWC_3 hWC_uC hV_uC hWB_q3
      omega
    rcases (show (k = 4 ∧ n = 13) ∨ k = 3 ∨ 14 ≤ n by omega) with ⟨rfl, rfl⟩ | rfl | h14
    · have hR' : R = 15 := by omega
      have hr' : r = 16 := by omega
      have hPC : uC * vC ≤ 30 := by
        rw [hR'] at hWC_3; linarith only [hWC_3, h3D]
      have hd5 : dC ≤ 5 := by
        have h1 := (Nat.add_le_add_right (le_max_left _ _) _).trans hlowC
        have h2 := Nat.mul_le_mul_left (13 + 1 - dC) hq3
        have htan := sq_pred_tangent dC 6 (by omega)
        clear hV hWB hWC hPK h3C h2Cu hlowC hquC hqvC hPB_uC hWC_3 hWC_uC hV_uC hWB_q3
        omega
      have hu4 : 4 ≤ uC := by
        clear hV hWB hWC hPK h3C hlowC hquC hqvC hPB_uC hWC_3 hWC_uC hV_uC hWB_q3; omega
      have hPB : uB * vB ≤ 165 := by
        have := Nat.mul_le_mul (show uB ≤ 11 by omega) (show vB ≤ 15 by omega); linarith
      rw [hR'] at hV
      clear hWB hWC hPK h3C h2Cu hlowC hquC hqvC hPB_uC hWC_3 hWC_uC hV_uC hWB_q3; omega
    · omega
    · omega
  have hcases : (quC = 1 ∧ qvC = 1) ∨ (quC = 0 ∧ qvC = 1) ∨ (quC = 0 ∧ qvC = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hu1 := hquC.2.1 rfl; have hv1 := hqvC.2.1 rfl
    have h3d : 2 * (n + 1) + dC ≤ WC := by
      have h1 := (Nat.add_le_add_right (le_max_right _ _) _).trans hlowC
      omega
    have hlinPC : 2 * R * (uC + vC) ≤ 4 * (uC * vC) + R * R := by
      have h1 : R ≤ 2 * uC := by omega
      have h2 : R ≤ 2 * vC := by omega
      zify at h1 h2 ⊢; nlinarith only [h1, h2]
    have hRc : 2 * WC + 2 * (uC + vC) + 2 * uC ≤ 7 * R + 6 :=
      Nat.le_of_mul_le_mul_left (c := R) (by linarith only [hWC_uC, hlinPC]) (by omega)
    clear hV hWB hWC hPK h2Cu hlowC hquC hqvC hPB_uC hWC_3 hWC_uC hV_uC hWB_q3 hlinPC
    omega
  · exact b3_c4_01_absurd h13 hk3 hk4 hR hr hh1 hX hV hV_uC hWB (hquC.1 rfl) (hqvC.2.1 rfl) hWB_q3
  · have hsq : (dC - 1) ^ 2 + (n + 1 - dC) * 2 ≤ WC :=
      (Nat.add_le_add_right (le_max_left _ _) _).trans hlowC
    have h3d : 3 * dC + (n + 1 - dC) * 2 ≤ WC :=
      (Nat.add_le_add_right (le_max_right _ _) _).trans hlowC
    exact b3_c4_02_absurd h13 hk3 hk4 hR hr hh1 huCR hvCR hX hdC hV hV_uC hWB hWC hWC_uC
      hWC_ub h3C h2Cu hsq h3d (hquC.1 rfl) (hqvC.2.2.1 rfl) hWB_q3

/-! ### `(b, c) = (4, 4)` subcase helpers (`n ≥ 13`, `dB + dC < n + 1`) -/

private theorem b4_c4_q00_absurd {n k R r h uB vB uC vC dB dC mB mC WB WC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hh1 : h ≤ 1) (hX : uB + uC ≤ R) (huBR : uB ≤ r) (hvBR : vB ≤ r) (huCR : uC ≤ r)
    (hvCR : vC ≤ r) (hsumD : dB + dC < n + 1)
    (hWsum : WB + WC ≤ 4 * R + 8) (h6W : h = 1 → 6 * (WB + WC) ≤ 18 * n + 30 * k - 5)
    (hVB : 3 * (R * WB) + R * (12 * n + 5) ≤ 12 * (uC * vC) + 12 * (R * R) + 36 * R)
    (hVC : 3 * (R * WC) + R * (12 * n + 5) ≤ 12 * (uB * vB) + 12 * (R * R) + 36 * R)
    (h3B : 3 * (r - uB + (r - vB) + (n + 1 - dB)) ≤ 4 * (n + 1 + k) + 1)
    (h3C : 3 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 4 * (n + 1 + k) + 1)
    (hWB : mB + (n + 1 - dB - dC) * (3 - h) ≤ WB)
    (hWC : mC + (n + 1 - dB - dC) * (3 - h) ≤ WC)
    (hmB : (dB - 1) ^ 2 ≤ mB) (hmC : (dC - 1) ^ 2 ≤ mC)
    (huB0 : 2 * uB ≤ r) (hvB0 : 2 * vB ≤ r) (huC0 : 2 * uC ≤ r) (hvC0 : 2 * vC ≤ r) : False := by
  have htanB6 := sq_pred_tangent dB 6 (by omega)
  have htanC6 := sq_pred_tangent dC 6 (by omega)
  have htanB7 := sq_pred_tangent dB 7 (by omega)
  have htanC7 := sq_pred_tangent dC 7 (by omega)
  rcases (show (k = 4 ∧ n = 13) ∨ (k = 3 ∧ n = 13) ∨ 14 ≤ n by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h14
  · have hR' : R = 15 := by omega
    have hr' : r = 16 := by omega
    have hPB64 : uB * vB ≤ 64 := Nat.mul_le_mul (show uB ≤ 8 by omega) (show vB ≤ 8 by omega)
    have hPC64 : uC * vC ≤ 64 := Nat.mul_le_mul (show uC ≤ 8 by omega) (show vC ≤ 8 by omega)
    rw [hR'] at hVB hVC
    have hWB35 : WB ≤ 35 := by omega
    have hWC35 : WC ≤ 35 := by omega
    have hdB6 : dB = 6 := by omega
    have hdC6 : dC = 6 := by omega
    omega
  · have h7B : 7 ≤ dB := by omega
    have h7C : 7 ≤ dC := by omega
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · omega
    · have := h6W rfl; omega
  · have h7B : 7 ≤ dB := by omega
    have h7C : 7 ≤ dC := by omega
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · omega
    · have := h6W rfl; omega

private theorem b4_c4_q01_absurd {n k R r h uB vB uC vC dB dC mB mC WB WC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hh1 : h ≤ 1) (hX : uB + uC ≤ R) (huBR : uB ≤ r) (hvBR : vB ≤ r) (huCR : uC ≤ r)
    (hvCR : vC ≤ r) (hsumD : dB + dC < n + 1)
    (hWsum : WB + WC ≤ 4 * R + 8) (h6W : h = 1 → 6 * (WB + WC) ≤ 18 * n + 30 * k - 5)
    (h3B : 3 * (r - uB + (r - vB) + (n + 1 - dB)) ≤ 4 * (n + 1 + k) + 1)
    (h3C : 3 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 4 * (n + 1 + k) + 1)
    (hWB : mB + (n + 1 - dB - dC) * (3 - h) ≤ WB)
    (hWC : mC + dB + (n + 1 - dB - dC) * (3 - h) ≤ WC)
    (hmB : (dB - 1) ^ 2 ≤ mB) (hmC6 : 6 * dC ≤ mC + 14) (hmC4 : 4 * dC ≤ mC + 4)
    (huB0 : 2 * uB ≤ r) (hvB0 : 2 * vB ≤ r)
    (hqC_v : 2 * uC ≤ r → r < 2 * vC ∧ 3 * vC ≤ 2 * r)
    (hsh : uB * (vB + vC - R) ≤ 2 ^ (n - 10 + h)) : False := by
  have hmB10 : 10 * dB ≤ mB + 35 := by
    have := sq_pred_tangent dB 6 (by omega); omega
  have hmB12 : 12 * dB ≤ mB + 48 := by
    have := sq_pred_tangent dB 7 (by omega); omega
  clear hmB
  have hdB_lb : 2 * n ≤ 3 * dB + k + 5 := by
    clear hWB hWC h3C hsh hWsum h6W hqC_v hmB10 hmB12 hmC6 hmC4; omega
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
  · rcases (show (k = 4 ∧ n = 13) ∨ (k = 3 ∧ n = 13) ∨ 14 ≤ n by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h14
    · rcases (show dB = 6 ∨ 7 ≤ dB by omega) with rfl | h7B
      · have huB8 : uB = 8 := by clear hWB hWC h3C hsh hWsum h6W hqC_v hmB10 hmB12 hmC6 hmC4; omega
        have hvB8 : vB = 8 := by clear hWB hWC h3C hsh hWsum h6W hqC_v hmB10 hmB12 hmC6 hmC4; omega
        have hvC9 : 9 ≤ vC := by have := hqC_v (by omega); omega
        have hpow : 2 ^ (13 - 10 + 0) = 8 := by norm_num
        rw [huB8, hvB8, hpow] at hsh
        clear hWB hWC h3B h3C hWsum h6W hqC_v hmB10 hmB12 hmC6 hmC4; omega
      · clear h3B h3C hsh h6W hqC_v huB0 hvB0; omega
    · have h7B : 7 ≤ dB := by
        clear hWB hWC h3C hsh hWsum h6W hqC_v hmB10 hmB12 hmC6 hmC4; omega
      clear h3B h3C hsh h6W hqC_v huB0 hvB0; omega
    · have h7B : 7 ≤ dB := by omega
      clear h3B h3C hsh h6W hqC_v huB0 hvB0; omega
  · have h6 := h6W rfl
    clear h3B h3C hsh h6W hqC_v huB0 hvB0; omega

private theorem b4_c4_q11_h1_edge {n R r uB vB uC vC dB dC mB mC WB WC : ℕ}
    (hn : n = 13 ∨ n = 14 ∨ n = 15) (hR : R + 2 = n + 4) (hr : r + 1 = n + 4)
    (huBR : uB ≤ r) (hvBR : vB ≤ r) (huCR : uC ≤ r) (hvCR : vC ≤ r) (hX : uB + uC ≤ R)
    (hsumD : dB + dC < n + 1)
    (hsum1 : R * (WB + WC) + (uB * vB + uC * vC) ≤ 4 * (R * R) + 6 * R)
    (h6W : 6 * (WB + WC) ≤ 18 * n + 115)
    (h3B : 3 * (r - uB + (r - vB) + (n + 1 - dB)) ≤ 4 * (n + 5) + 1)
    (h3C : 3 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 4 * (n + 5) + 1)
    (hWB : mB + dC + 2 * (n + 1 - dB - dC) ≤ WB)
    (hWC : mC + dB + 2 * (n + 1 - dB - dC) ≤ WC)
    (hmBsq : (dB - 1) ^ 2 ≤ mB) (hmCsq : (dC - 1) ^ 2 ≤ mC)
    (hmB3 : 3 * dB ≤ mB) (hmC3 : 3 * dC ≤ mC)
    (hqB : 3 * uB ≤ 2 * r ∧ 3 * vB ≤ 2 * r ∧ (2 * uB ≤ r ∨ 2 * vB ≤ r))
    (hqC : 3 * uC ≤ 2 * r ∧ 3 * vC ≤ 2 * r ∧ (2 * uC ≤ r ∨ 2 * vC ≤ r)) : False := by
  have hmB10 : 10 * dB ≤ mB + 35 := by have := sq_pred_tangent dB 6 (by omega); omega
  have hmC10 : 10 * dC ≤ mC + 35 := by have := sq_pred_tangent dC 6 (by omega); omega
  have hmB8 : 8 * dB ≤ mB + 24 := by have := sq_pred_tangent dB 5 (by omega); omega
  have hmC8 : 8 * dC ≤ mC + 24 := by have := sq_pred_tangent dC 5 (by omega); omega
  clear hmBsq hmCsq
  rcases hn with rfl | rfl | rfl
  · have hR' : R = 15 := by omega
    have hr' : r = 16 := by omega
    rw [hR'] at hsum1 hX; rw [hr'] at h3B h3C hqB hqC huBR hvBR huCR hvCR
    have hdB5 : dB ≤ 5 := by clear h3B h3C hqB hqC hsum1 hX; omega
    have hdC5 : dC ≤ 5 := by clear h3B h3C hqB hqC hsum1 hX; omega
    rcases (show (dB = 4 ∧ dC = 5) ∨ (dB = 5 ∧ dC = 4) ∨ (dB = 5 ∧ dC = 5) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hvB10 : vB = 10 := by clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega
      have hvC10 : vC = 10 := by clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega
      rw [hvB10, hvC10] at hsum1
      have h1 : uB * 10 + uC * 10 = 150 := by
        clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega
      clear h3B h3C hqB hqC; omega
    · have hvB10 : vB = 10 := by clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega
      have hvC10 : vC = 10 := by clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega
      rw [hvB10, hvC10] at hsum1
      have h1 : uB * 10 + uC * 10 = 150 := by
        clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega
      clear h3B h3C hqB hqC; omega
    · have hW58 : 58 ≤ WB + WC := by clear h3B h3C hqB hqC hsum1 hX; omega
      have hu_ge : 14 ≤ uB + uC := by clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega
      have hvB9 : 9 ≤ vB := by clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega
      have hvC9 : 9 ≤ vC := by clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega
      have hP : 126 ≤ uB * vB + uC * vC := by
        have h1 := Nat.mul_le_mul_left uB hvB9
        have h2 := Nat.mul_le_mul_left uC hvC9
        linarith only [h1, h2, hu_ge]
      clear h3B h3C hqB hqC hWB hWC; omega
  · have hR' : R = 16 := by omega
    have hr' : r = 17 := by omega
    rw [hR'] at hsum1 hX; rw [hr'] at h3B h3C hqB hqC huBR hvBR huCR hvCR
    have hdB5 : dB ≤ 5 := by clear h3B h3C hqB hqC hsum1 hX; omega
    have hdC5 : dC ≤ 5 := by clear h3B h3C hqB hqC hsum1 hX; omega
    have hW61 : 61 ≤ WB + WC := by
      rcases (show (dB = 4 ∧ dC = 5) ∨ (dB = 5 ∧ dC = 4) ∨ (dB = 5 ∧ dC = 5) by omega) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear h3B h3C hqB hqC hsum1 hX; omega)
    have hu_ge : 15 ≤ uB + uC := by clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega
    have hvB10 : 10 ≤ vB := by clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega
    have hvC10 : 10 ≤ vC := by clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega
    have hP : 150 ≤ uB * vB + uC * vC := by
      have h1 := Nat.mul_le_mul_left uB hvB10
      have h2 := Nat.mul_le_mul_left uC hvC10
      linarith only [h1, h2, hu_ge]
    clear h3B h3C hqB hqC hWB hWC; omega
  · have hR' : R = 17 := by omega
    have hr' : r = 18 := by omega
    rw [hR'] at hX; rw [hr'] at h3B h3C hqB hqC huBR hvBR huCR hvCR
    have hdB4 : dB ≤ 4 := by clear h3B h3C hqB hqC hsum1 hX; omega
    have hdC4 : dC ≤ 4 := by clear h3B h3C hqB hqC hsum1 hX; omega
    clear hWB hWC hsum1 h6W hmB10 hmC10 hmB8 hmC8 hmB3 hmC3; omega

private theorem b4_c4_q11_h0_edge {n R r uB vB uC vC dB dC mB mC WB WC : ℕ}
    (hn : n = 13 ∨ n = 14) (hR : R + 2 = n + 4) (hr : r + 1 = n + 4)
    (_huBR : uB ≤ r) (_hvBR : vB ≤ r) (_huCR : uC ≤ r) (hvCR : vC ≤ r) (hX : uB + uC ≤ R)
    (hsumD : dB + dC < n + 1) (hWsum : WB + WC ≤ 4 * R + 8)
    (h3B : 3 * (r - uB + (r - vB) + (n + 1 - dB)) ≤ 4 * (n + 5) + 1)
    (h3C : 3 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 4 * (n + 5) + 1)
    (hWB : mB + dC + 3 * (n + 1 - dB - dC) ≤ WB)
    (hWC : mC + dB + 3 * (n + 1 - dB - dC) ≤ WC)
    (hmBsq : (dB - 1) ^ 2 ≤ mB) (hmCsq : (dC - 1) ^ 2 ≤ mC)
    (hmB5 : 5 * dB ≤ mB + 9) (hmC5 : 5 * dC ≤ mC + 9)
    (hmB3 : 3 * dB ≤ mB) (hmC3 : 3 * dC ≤ mC)
    (hqB : 3 * uB ≤ 2 * r ∧ 3 * vB ≤ 2 * r) (hqC : 3 * uC ≤ 2 * r ∧ 3 * vC ≤ 2 * r)
    (hsh : uB * (vB + vC - R) ≤ 2 ^ (n - 10)) : False := by
  have hmB10 : 10 * dB ≤ mB + 35 := by have := sq_pred_tangent dB 6 (by omega); omega
  have hmC10 : 10 * dC ≤ mC + 35 := by have := sq_pred_tangent dC 6 (by omega); omega
  clear hmBsq hmCsq
  rcases hn with rfl | rfl
  · have hpow : 2 ^ (13 - 10) = 8 := by norm_num
    rw [hpow] at hsh
    have hdB5 : dB ≤ 5 := by clear h3B h3C hqB hqC hsh hX; omega
    have hdC5 : dC ≤ 5 := by clear h3B h3C hqB hqC hsh hX; omega
    have huB7 : 7 ≤ uB := by clear hWB hWC hWsum hsh hmB10 hmC10 hmB5 hmC5 hmB3 hmC3; omega
    have hv4 : 4 ≤ vB + vC - R := by clear hWB hWC hWsum hsh hmB10 hmC10 hmB5 hmC5 hmB3 hmC3; omega
    have := Nat.mul_le_mul huB7 hv4; omega
  · have hpow : 2 ^ (14 - 10) = 16 := by norm_num
    rw [hpow] at hsh
    have hdB5 : dB = 5 := by clear h3B h3C hqB hqC hsh hX; omega
    have hdC5 : dC = 5 := by clear h3B h3C hqB hqC hsh hX; omega
    have huB8 : 8 ≤ uB := by clear hWB hWC hWsum hsh hmB10 hmC10 hmB5 hmC5 hmB3 hmC3; omega
    have hv6 : 6 ≤ vB + vC - R := by clear hWB hWC hWsum hsh hmB10 hmC10 hmB5 hmC5 hmB3 hmC3; omega
    have := Nat.mul_le_mul huB8 hv6; omega

private theorem b4_c4_sumD_lt {n k R dB dC WB WC : ℕ}
    (h13 : 13 ≤ n) (hk4 : k ≤ 4) (hR : R + 2 = n + k)
    (hWsum : WB + WC ≤ 4 * R + 8)
    (hBsq : (dB - 1) ^ 2 ≤ WB) (hCsq : (dC - 1) ^ 2 ≤ WC) : dB + dC < n + 1 := by
  by_contra hge
  rcases (show dB = 0 ∨ dC = 0 ∨ (1 ≤ dB ∧ 1 ≤ dC) by omega) with rfl | rfl | ⟨h1, h2⟩
  · have h1' : n ^ 2 ≤ 4 * R + 8 := by
      have := Nat.pow_le_pow_left (show n ≤ dC - 1 by omega) 2; linarith only [this, hCsq, hWsum]
    zify at h13 hk4 hR h1'; nlinarith only [h13, hk4, hR, h1']
  · have h1' : n ^ 2 ≤ 4 * R + 8 := by
      have := Nat.pow_le_pow_left (show n ≤ dB - 1 by omega) 2; linarith only [this, hBsq, hWsum]
    zify at h13 hk4 hR h1'; nlinarith only [h13, hk4, hR, h1']
  · obtain ⟨a, ha⟩ : ∃ a, a + 1 = dB := ⟨dB - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, b + 1 = dC := ⟨dC - 1, by omega⟩
    have hsqB : a ^ 2 ≤ WB := by
      have hs : dB - 1 = a := by omega
      rw [hs] at hBsq; exact hBsq
    have hsqC : b ^ 2 ≤ WC := by
      have hs : dC - 1 = b := by omega
      rw [hs] at hCsq; exact hCsq
    have hcs : (n - 1) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      have hab : n - 1 ≤ a + b := by omega
      have h1' : (n - 1) ^ 2 ≤ (a + b) ^ 2 := Nat.pow_le_pow_left hab 2
      zify at h1' ⊢; nlinarith only [h1', sq_nonneg ((a : ℤ) - b)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have hsub : m + 13 - 1 = m + 12 := by omega
    rw [hsub] at hcs
    have hfin : (m + 12) ^ 2 ≤ 2 * (4 * R + 8) := by linarith only [hcs, hsqB, hsqC, hWsum]
    zify at hk4 hR hfin; nlinarith only [hk4, hR, hfin]

private theorem b4_c4_q02_12_absurd {n k R h dB dC mB mC WB WC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hh1 : h ≤ 1)
    (hsumD : dB + dC < n + 1) (hWsum : WB + WC ≤ 4 * R + 8)
    (h6W : h = 1 → 6 * (WB + WC) ≤ 18 * n + 30 * k - 5)
    (hWC : mC + dB * 2 + (n + 1 - dB - dC) * (3 - h) ≤ WC)
    (hmB : (dB - 1) ^ 2 ≤ mB) (hmB4 : 4 * dB ≤ mB + 4) (hmB3 : 3 * dB ≤ mB)
    (hmC6 : 6 * dC ≤ mC + 14) (hmC5 : 5 * dC ≤ mC + 9)
    (hmC4 : 4 * dC ≤ mC + 4) (hmC3 : 3 * dC ≤ mC)
    (hbranch : (6 ≤ dB ∧ mB + (n + 1 - dB - dC) * (3 - h) ≤ WB) ∨
      (3 ≤ dB ∧ mB + dC + (n + 1 - dB - dC) * (3 - h) ≤ WB)) : False := by
  have hmB10 : 10 * dB ≤ mB + 35 := by have := sq_pred_tangent dB 6 (by omega); omega
  rcases hbranch with ⟨hdB6, hWB⟩ | ⟨hdB3, hWB⟩
  · rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · omega
    · have := h6W rfl; omega
  · rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · omega
    · have := h6W rfl; omega

private theorem b4_c4_large_q_absurd {n k R r h uB vB uC vC dB dC mB mC WB WC quB qvB quC qvC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hh1 : h ≤ 1) (hdB : dB ≤ n + 1) (hdC : dC ≤ n + 1) (hqle : quB + qvB ≤ quC + qvC)
    (hV : R * (12 * n + 5) ≤ 6 * (uB * vB + uC * vC) + 6 * (R * R) + 24 * R)
    (hWC : R * WC + 2 * (uB * vB + uC * vC) ≤ (4 - h) * (uB * vB) + 2 * (R * R) + (4 - h) * R)
    (hWsum : WB + WC ≤ 4 * R + 8) (h6W_h1 : h = 1 → 6 * (WB + WC) ≤ 18 * n + 30 * k - 5)
    (hdsum : n + 14 ≤ 3 * (dB + dC) + 5 * k)
    (hmB3 : 3 * dB ≤ mB) (hmC3 : 3 * dC ≤ mC)
    (hlowB : mB + (n + 1 - dB - (n + 1 - dB - dC)) * (quB + qvB) +
      (n + 1 - dB - dC) * max (quB + qvB) (3 - h) ≤ WB)
    (hlowC : mC + (n + 1 - dC - (n + 1 - dB - dC)) * (quC + qvC) +
      (n + 1 - dB - dC) * max (quC + qvC) (3 - h) ≤ WC)
    (hquB : (quB = 0 → 2 * uB ≤ r) ∧ (quB = 1 → r < 2 * uB ∧ 3 * uB ≤ 2 * r))
    (hqvB : (qvB = 0 → 2 * vB ≤ r) ∧ (qvB = 1 → r < 2 * vB ∧ 3 * vB ≤ 2 * r))
    (hlarge : 2 ≤ quB + qvB ∨ 3 ≤ quC + qvC) : False := by
  set qB := quB + qvB; set qC := quC + qvC
  have hdB_sub : dB + (n + 1 - dB) = n + 1 := Nat.add_sub_of_le hdB
  have hdC_sub : dC + (n + 1 - dC) = n + 1 := Nat.add_sub_of_le hdC
  have hsubB : (n + 1 - dB - (n + 1 - dB - dC)) + (n + 1 - dB - dC) = n + 1 - dB :=
    Nat.sub_add_cancel (Nat.sub_le _ _)
  have hsubC : (n + 1 - dC - (n + 1 - dB - dC)) + (n + 1 - dB - dC) = n + 1 - dC :=
    Nat.sub_add_cancel (by omega)
  by_cases h23 : 2 ≤ qB ∧ 3 ≤ qC
  · have hB : 2 * (n + 1) ≤ WB := by
      have h2 := Nat.mul_le_mul_left (n + 1 - dB - (n + 1 - dB - dC)) h23.1
      have h3 := Nat.mul_le_mul_left (n + 1 - dB - dC) (h23.1.trans (le_max_left qB (3 - h)))
      linarith only [hlowB, hmB3, h2, h3, hsubB, hdB_sub]
    have hC : 3 * (n + 1) ≤ WC := by
      have h2 := Nat.mul_le_mul_left (n + 1 - dC - (n + 1 - dB - dC)) h23.2
      have h3 := Nat.mul_le_mul_left (n + 1 - dB - dC) (h23.2.trans (le_max_left qC (3 - h)))
      linarith only [hlowC, hmC3, h2, h3, hsubC, hdC_sub]
    linarith only [h13, hk4, hR, hWsum, hB, hC]
  by_cases h22 : qB = 2 ∧ qC = 2
  · rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · have hB : 2 * (n + 1) + dB + (n + 1 - dB - dC) ≤ WB := by
        have h2 : max qB 3 = 3 := by omega
        rw [h2, h22.1] at hlowB; linarith only [hlowB, hmB3, hdB_sub, hsubB]
      have hC : 2 * (n + 1) + dC + (n + 1 - dB - dC) ≤ WC := by
        have h2 : max qC 3 = 3 := by omega
        rw [h2, h22.2] at hlowC; linarith only [hlowC, hmC3, hdC_sub, hsubC]
      have hgeD : n + 1 ≤ dB + dC + (n + 1 - dB - dC) := by omega
      linarith only [h13, hk4, hR, hWsum, hB, hC, hgeD]
    · have h6W := h6W_h1 rfl
      have hB : 2 * (n + 1) + dB ≤ WB := by
        have h2 : max qB 2 = 2 := by omega
        rw [h2, h22.1] at hlowB; linarith only [hlowB, hmB3, hdB_sub, hsubB]
      have hC : 2 * (n + 1) + dC ≤ WC := by
        have h2 : max qC 2 = 2 := by omega
        rw [h2, h22.2] at hlowC; linarith only [hlowC, hmC3, hdC_sub, hsubC]
      have h18 : 18 * n + 30 * k - 5 + 5 = 18 * n + 30 * k := by omega
      linarith only [h13, hk3, hk4, h6W, hdsum, hB, hC, h18]
  have hC3 : 3 ≤ qC := by omega
  have hPB_ub : 3 * (uB * vB) ≤ r * r := by
    have hcases : (quB = 0 ∧ qvB = 0) ∨ (quB = 0 ∧ qvB = 1) ∨ (quB = 1 ∧ qvB = 0) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := Nat.mul_le_mul (hquB.1 h1) (hqvB.1 h2); nlinarith only [this]
    · have := Nat.mul_le_mul (hquB.1 h1) (hqvB.2 h2).2; nlinarith only [this]
    · have := Nat.mul_le_mul (hquB.2 h1).2 (hqvB.1 h2); nlinarith only [this]
  have hWC3 : 3 * (n + 1) ≤ WC := by
    have h2 := Nat.mul_le_mul_left (n + 1 - dC - (n + 1 - dB - dC)) hC3
    have h3 := Nat.mul_le_mul_left (n + 1 - dB - dC) (hC3.trans (le_max_left qC (3 - h)))
    linarith only [hlowC, hmC3, h2, h3, hsubC, hdC_sub]
  have hcomb : 3 * (R * WC) + R * (12 * n + 5) ≤ 12 * (uB * vB) + 12 * (R * R) + 36 * R := by
    have h1 : (4 - h) * (uB * vB) ≤ 4 * (uB * vB) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (4 - h) * R ≤ 4 * R := Nat.mul_le_mul_right _ (by omega)
    linarith only [hWC, hV, h1, h2]
  have hm := Nat.mul_le_mul_left R hWC3
  have hfin : R * (21 * n + 14) ≤ 4 * (r * r) + 12 * (R * R) + 36 * R := by
    linarith only [hcomb, hPB_ub, hm]
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
    · zify at h13 hR hr hfin; nlinarith only [h13, hR, hr, hfin]

private theorem sub_sub_cancel_of_lt {N a b : ℕ} (h : a + b < N) :
    N - a - (N - a - b) = b := by omega

private theorem b4_c4_q11_absurd {n k R r h uB vB uC vC dB dC mB mC WB WC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hh1 : h ≤ 1) (huBR : uB ≤ r) (hvBR : vB ≤ r) (huCR : uC ≤ r) (hvCR : vC ≤ r)
    (hX : uB + uC ≤ R) (hsumD : dB + dC < n + 1)
    (hsum : R * (WB + WC) + h * (uB * vB + uC * vC) ≤ 4 * (R * R) + 2 * (4 - h) * R)
    (hWsum : WB + WC ≤ 4 * R + 8) (h6W_h1 : h = 1 → 6 * (WB + WC) ≤ 18 * n + 30 * k - 5)
    (h3B : 3 * (r - uB + (r - vB) + (n + 1 - dB)) ≤ 4 * (n + 1 + k) + 1)
    (h3C : 3 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 4 * (n + 1 + k) + 1)
    (hWB1 : mB + dC + (n + 1 - dB - dC) * (3 - h) ≤ WB)
    (hWC1 : mC + dB + (n + 1 - dB - dC) * (3 - h) ≤ WC)
    (hmBsq : (dB - 1) ^ 2 ≤ mB) (hmCsq : (dC - 1) ^ 2 ≤ mC)
    (hB5 : 5 * dB ≤ mB + 9) (hC5 : 5 * dC ≤ mC + 9)
    (hB3 : 3 * dB ≤ mB) (hC3 : 3 * dC ≤ mC)
    (hqB_b : 3 * uB ≤ 2 * r ∧ 3 * vB ≤ 2 * r ∧ (2 * uB ≤ r ∨ 2 * vB ≤ r))
    (hqC_b : 3 * uC ≤ 2 * r ∧ 3 * vC ≤ 2 * r ∧ (2 * uC ≤ r ∨ 2 * vC ≤ r))
    (hsh : uB * (vB + vC - R) ≤ 2 ^ (n - 10 + h)) : False := by
  have hsubD : dB + dC + (n + 1 - dB - dC) = n + 1 := by omega
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
  · rcases (show (k = 4 ∧ (n = 13 ∨ n = 14)) ∨ k = 3 ∨ (k = 4 ∧ 15 ≤ n) by omega) with
        ⟨rfl, hn⟩ | rfl | ⟨rfl, h15⟩
    · exact b4_c4_q11_h0_edge hn hR hr huBR hvBR huCR hvCR hX hsumD hWsum h3B h3C
        (by simpa [mul_comm] using hWB1) (by simpa [mul_comm] using hWC1)
        hmBsq hmCsq hB5 hC5 hB3 hC3 ⟨hqB_b.1, hqB_b.2.1⟩ ⟨hqC_b.1, hqC_b.2.1⟩ (by simpa using hsh)
    · have hB' : mB + dC + (n + 1 - dB - dC) * 3 ≤ WB := hWB1
      have hC' : mC + dB + (n + 1 - dB - dC) * 3 ≤ WC := hWC1
      linarith only [h13, hR, hWsum, hB', hC', hB5, hC5, hsubD]
    · have hB' : mB + dC + (n + 1 - dB - dC) * 3 ≤ WB := hWB1
      have hC' : mC + dB + (n + 1 - dB - dC) * 3 ≤ WC := hWC1
      linarith only [h15, hR, hWsum, hB', hC', hB5, hC5, hsubD]
  · have h6W := h6W_h1 rfl
    rcases (show (k = 4 ∧ (n = 13 ∨ n = 14 ∨ n = 15)) ∨ k = 3 ∨ (k = 4 ∧ 16 ≤ n) by omega) with
        ⟨rfl, hn⟩ | rfl | ⟨rfl, h16⟩
    · exact b4_c4_q11_h1_edge hn hR hr huBR hvBR huCR hvCR hX hsumD (by simpa using hsum) h6W
        h3B h3C (by simpa [mul_comm] using hWB1) (by simpa [mul_comm] using hWC1)
        hmBsq hmCsq hB3 hC3 hqB_b hqC_b
    · have hB' : mB + dC + (n + 1 - dB - dC) * 2 ≤ WB := hWB1
      have hC' : mC + dB + (n + 1 - dB - dC) * 2 ≤ WC := hWC1
      have h18 : 18 * n + 30 * 3 - 5 + 5 = 18 * n + 90 := by omega
      linarith only [h13, h6W, hB', hC', hB3, hC3, hsubD, h18]
    · have hB' : mB + dC + (n + 1 - dB - dC) * 2 ≤ WB := hWB1
      have hC' : mC + dB + (n + 1 - dB - dC) * 2 ≤ WC := hWC1
      have h18 : 18 * n + 30 * 4 - 5 + 5 = 18 * n + 120 := by omega
      linarith only [h16, h6W, hB', hC', hB3, hC3, hsubD, h18]

/-- **Exclusion for `(b, c) = (4, 4)` (`n ≥ 13`, `k ∈ {3, 4}`, `h ≤ 1`, WLOG `qB ≤ qC`).** -/
theorem both_atomic_b4_c4_arith {n k R r h uB vB uC vC dB dC WB WC quB qvB quC qvC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hh1 : h ≤ 1) (huBR : uB ≤ R) (hvBR : vB ≤ R) (huCR : uC ≤ R) (hvCR : vC ≤ R)
    (hX : uB + uC ≤ R) (hdB : dB ≤ n + 1) (hdC : dC ≤ n + 1) (hqle : quB + qvB ≤ quC + qvC)
    (hV : R * (12 * n + 5) ≤ 6 * (uB * vB + uC * vC) + 6 * (R * R) + 24 * R)
    (hWB : R * WB + 2 * (uB * vB + uC * vC) ≤ (4 - h) * (uC * vC) + 2 * (R * R) + (4 - h) * R)
    (hWC : R * WC + 2 * (uB * vB + uC * vC) ≤ (4 - h) * (uB * vB) + 2 * (R * R) + (4 - h) * R)
    (h3B : 3 * (r - uB + (r - vB) + (n + 1 - dB)) ≤ 4 * (n + 1 + k) + 1)
    (h3C : 3 * (r - uC + (r - vC) + (n + 1 - dC)) ≤ 4 * (n + 1 + k) + 1)
    (h2Bu : 3 * (r - uB + (n + 1 - dB)) ≤ 4 * r)
    (h2Cu : 3 * (r - uC + (n + 1 - dC)) ≤ 4 * r)
    (hlowB : let both := n + 1 - dB - dC
      max ((dB - 1) ^ 2) (3 * dB) + (n + 1 - dB - both) * (quB + qvB) +
        both * max (quB + qvB) (3 - h) ≤ WB)
    (hlowC : let both := n + 1 - dB - dC
      max ((dC - 1) ^ 2) (3 * dC) + (n + 1 - dC - both) * (quC + qvC) +
        both * max (quC + qvC) (3 - h) ≤ WC)
    (hquB : (quB = 0 → 2 * uB ≤ r) ∧ (quB = 1 → r < 2 * uB ∧ 3 * uB ≤ 2 * r) ∧
      (quB = 2 → 2 * r < 3 * uB ∧ 5 * uB ≤ 4 * r) ∧
      (quB = 3 → 4 * r < 5 * uB ∧ 9 * uB ≤ 8 * r) ∧ (quB = 4 → 8 * r < 9 * uB))
    (hqvB : (qvB = 0 → 2 * vB ≤ r) ∧ (qvB = 1 → r < 2 * vB ∧ 3 * vB ≤ 2 * r) ∧
      (qvB = 2 → 2 * r < 3 * vB ∧ 5 * vB ≤ 4 * r) ∧
      (qvB = 3 → 4 * r < 5 * vB ∧ 9 * vB ≤ 8 * r) ∧ (qvB = 4 → 8 * r < 9 * vB))
    (hquC : (quC = 0 → 2 * uC ≤ r) ∧ (quC = 1 → r < 2 * uC ∧ 3 * uC ≤ 2 * r) ∧
      (quC = 2 → 2 * r < 3 * uC ∧ 5 * uC ≤ 4 * r) ∧
      (quC = 3 → 4 * r < 5 * uC ∧ 9 * uC ≤ 8 * r) ∧ (quC = 4 → 8 * r < 9 * uC))
    (hqvC : (qvC = 0 → 2 * vC ≤ r) ∧ (qvC = 1 → r < 2 * vC ∧ 3 * vC ≤ 2 * r) ∧
      (qvC = 2 → 2 * r < 3 * vC ∧ 5 * vC ≤ 4 * r) ∧
      (qvC = 3 → 4 * r < 5 * vC ∧ 9 * vC ≤ 8 * r) ∧ (qvC = 4 → 8 * r < 9 * vC))
    (hquB4 : quB ≤ 4) (hqvB4 : qvB ≤ 4) (hquC4 : quC ≤ 4) (hqvC4 : qvC ≤ 4)
    (hsh : uB * (vB + vC - R) ≤ 2 ^ (n - 10 + h)) : False := by
  set qB := quB + qvB
  set qC := quC + qvC
  set mB := max ((dB - 1) ^ 2) (3 * dB)
  set mC := max ((dC - 1) ^ 2) (3 * dC)
  have hmBsq : (dB - 1) ^ 2 ≤ mB := le_max_left _ _
  have hmCsq : (dC - 1) ^ 2 ≤ mC := le_max_left _ _
  have hBm := max_sq_three_sub_le dB
  have hCm := max_sq_three_sub_le dC
  have hsum : R * (WB + WC) + h * (uB * vB + uC * vC) ≤ 4 * (R * R) + 2 * (4 - h) * R := by
    have heq : 4 * (uB * vB + uC * vC) =
        h * (uB * vB + uC * vC) + (4 - h) * (uB * vB + uC * vC) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    linarith only [hWB, hWC, heq]
  have hWsum : WB + WC ≤ 4 * R + 8 := by
    have h1 : R * (WB + WC) ≤ R * (4 * R + 8) := by
      have h2 : 2 * (4 - h) * R ≤ 8 * R := Nat.mul_le_mul_right R (by omega)
      have h3 : R * (4 * R + 8) = 4 * (R * R) + 8 * R := by ring
      linarith only [hsum, h2, h3, Nat.zero_le (h * (uB * vB + uC * vC))]
    exact Nat.le_of_mul_le_mul_left (c := R) h1 (by linarith only [h13, hk3, hR])
  have h6W_h1 : h = 1 → 6 * (WB + WC) ≤ 18 * n + 30 * k - 5 := by
    intro hh; subst hh
    have hsum1 : R * (WB + WC) + (uB * vB + uC * vC) ≤ 4 * (R * R) + 6 * R := by
      simpa using hsum
    have h1 : R * (6 * (WB + WC) + 12 * n + 5) ≤ R * (30 * R + 60) := by
      have h3 : R * (6 * (WB + WC) + 12 * n + 5) = 6 * (R * (WB + WC)) + R * (12 * n + 5) := by ring
      have h4 : R * (30 * R + 60) = 30 * (R * R) + 60 * R := by ring
      linarith only [hsum1, hV, h3, h4]
    have h2 := Nat.le_of_mul_le_mul_left (c := R) h1 (by linarith only [h13, hk3, hR])
    have h18 : 18 * n + 30 * k - 5 + 5 = 18 * n + 30 * k :=
      Nat.sub_add_cancel (by linarith only [h13, hk3])
    linarith only [h2, hR, h18]
  -- Cases 1–3: `qB ≥ 2` or `qC ≥ 3`.
  by_cases hlg : 2 ≤ qB ∨ 3 ≤ qC
  · have hdsum : n + 14 ≤ 3 * (dB + dC) + 5 * k := by
      clear hlowB hlowC h3B h3C hquB hqvB hquC hqvC hV hWB hWC hsum hsh hBm hCm hmBsq hmCsq
      omega
    exact b4_c4_large_q_absurd h13 hk3 hk4 hR hr hh1 hdB hdC hqle hV hWC hWsum h6W_h1
      hdsum hBm.2.2.2 hCm.2.2.2 hlowB hlowC ⟨hquB.1, hquB.2.1⟩ ⟨hqvB.1, hqvB.2.1⟩ hlg
  -- Now `qB ≤ 1` and `qC ≤ 2`. First prove `dB + dC < n + 1` via Cauchy-Schwarz.
  have hsumD : dB + dC < n + 1 :=
    b4_c4_sumD_lt h13 hk4 hR hWsum
      (hmBsq.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hlowB)))
      (hmCsq.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hlowC)))
  have hRr : R ≤ r := by linarith only [hR, hr]
  have hWB_s : mB + dC * qB + (n + 1 - dB - dC) * (3 - h) ≤ WB := by
    have h1 : n + 1 - dB - (n + 1 - dB - dC) = dC := sub_sub_cancel_of_lt hsumD
    have h2 := Nat.mul_le_mul_left (n + 1 - dB - dC) (le_max_right qB (3 - h))
    have hlow' : mB + (n + 1 - dB - (n + 1 - dB - dC)) * qB +
        (n + 1 - dB - dC) * max qB (3 - h) ≤ WB := hlowB
    rw [h1] at hlow'; linarith only [hlow', h2]
  have hWC_s : mC + dB * qC + (n + 1 - dB - dC) * (3 - h) ≤ WC := by
    have h1 : n + 1 - dC - (n + 1 - dB - dC) = dB := by
      rw [Nat.sub_right_comm (n + 1) dB dC]
      exact sub_sub_cancel_of_lt (by rw [add_comm]; exact hsumD)
    have h2 := Nat.mul_le_mul_left (n + 1 - dB - dC) (le_max_right qC (3 - h))
    have hlow' : mC + (n + 1 - dC - (n + 1 - dB - dC)) * qC +
        (n + 1 - dB - dC) * max qC (3 - h) ≤ WC := hlowC
    rw [h1] at hlow'; linarith only [hlow', h2]
  have hqpairs : (qB = 0 ∧ qC = 0) ∨ (qB = 0 ∧ qC = 1) ∨ (qB = 1 ∧ qC = 1) ∨
      (qB = 0 ∧ qC = 2) ∨ (qB = 1 ∧ qC = 2) := by omega
  rcases hqpairs with ⟨hqB0, hqC0⟩ | ⟨hqB0, hqC1⟩ | ⟨hqB1', hqC1⟩ |
      ⟨hqB0, hqC2⟩ | ⟨hqB1', hqC2⟩
  · have hVB : 3 * (R * WB) + R * (12 * n + 5) ≤ 12 * (uC * vC) + 12 * (R * R) + 36 * R := by
      have h1 : (4 - h) * (uC * vC) ≤ 4 * (uC * vC) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (4 - h) * R ≤ 4 * R := Nat.mul_le_mul_right _ (by omega)
      linarith only [hWB, hV, h1, h2]
    have hVC : 3 * (R * WC) + R * (12 * n + 5) ≤ 12 * (uB * vB) + 12 * (R * R) + 36 * R := by
      have h1 : (4 - h) * (uB * vB) ≤ 4 * (uB * vB) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (4 - h) * R ≤ 4 * R := Nat.mul_le_mul_right _ (by omega)
      linarith only [hWC, hV, h1, h2]
    exact b4_c4_q00_absurd h13 hk3 hk4 hR hr hh1 hX (by omega) (by omega) (by omega) (by omega)
      hsumD hWsum h6W_h1 hVB hVC h3B h3C (by simpa [hqB0] using hWB_s) (by simpa [hqC0] using hWC_s)
      hmBsq hmCsq (hquB.1 (by omega)) (hqvB.1 (by omega)) (hquC.1 (by omega)) (hqvC.1 (by omega))
  · exact b4_c4_q01_absurd h13 hk3 hk4 hR hr hh1 hX (by omega) (by omega) (by omega) (by omega)
      hsumD hWsum h6W_h1 h3B h3C (by simpa [hqB0] using hWB_s) (by simpa [hqC1] using hWC_s)
      hmBsq hCm.1 hCm.2.2.1 (hquB.1 (by omega)) (hqvB.1 (by omega)) (fun hu => by
        have hqv1 : qvC = 1 := by
          by_contra hne
          have := (hquC.2.1 (by omega)).1; omega
        exact hqvC.2.1 hqv1) hsh
  · have hqB_b : 3 * uB ≤ 2 * r ∧ 3 * vB ≤ 2 * r ∧ (2 * uB ≤ r ∨ 2 * vB ≤ r) := by
      rcases (show (quB = 0 ∧ qvB = 1) ∨ (quB = 1 ∧ qvB = 0) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hquB.1 h1; have := hqvB.2.1 h2; omega
      · have := hquB.2.1 h1; have := hqvB.1 h2; omega
    have hqC_b : 3 * uC ≤ 2 * r ∧ 3 * vC ≤ 2 * r ∧ (2 * uC ≤ r ∨ 2 * vC ≤ r) := by
      rcases (show (quC = 0 ∧ qvC = 1) ∨ (quC = 1 ∧ qvC = 0) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hquC.1 h1; have := hqvC.2.1 h2; omega
      · have := hquC.2.1 h1; have := hqvC.1 h2; omega
    rw [hqB1', mul_one] at hWB_s
    rw [hqC1, mul_one] at hWC_s
    exact b4_c4_q11_absurd h13 hk3 hk4 hR hr hh1 (huBR.trans hRr) (hvBR.trans hRr)
      (huCR.trans hRr) (hvCR.trans hRr) hX hsumD hsum hWsum h6W_h1 h3B h3C hWB_s hWC_s
      hmBsq hmCsq hBm.2.1 hCm.2.1 hBm.2.2.2 hCm.2.2.2 hqB_b hqC_b hsh
  · have huB0 := hquB.1 (by omega); have hvB0 := hqvB.1 (by omega)
    have hdB6 : 6 ≤ dB := by
      clear hlowB hlowC h3C h2Bu h2Cu hquB hqvB hquC hqvC hV hWB hWC hsum hsh hBm hCm hWB_s hWC_s
      omega
    exact b4_c4_q02_12_absurd h13 hk3 hk4 hR hh1 hsumD hWsum h6W_h1
      (by simpa [hqC2] using hWC_s) hmBsq hBm.2.2.1 hBm.2.2.2 hCm.1 hCm.2.1 hCm.2.2.1 hCm.2.2.2
      (Or.inl ⟨hdB6, by simpa [hqB0] using hWB_s⟩)
  · have hdB3 : 3 ≤ dB := by
      rcases (show (quB = 0 ∧ qvB = 1) ∨ (quB = 1 ∧ qvB = 0) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hquB.1 h1; have := hqvB.2.1 h2
        clear hlowB hlowC h3C h2Bu h2Cu hquB hqvB hquC hqvC hV hWB hWC hsum hsh hBm hCm hWB_s hWC_s
        omega
      · have := hquB.2.1 h1; have := hqvB.1 h2
        clear hlowB hlowC h3C h2Bu h2Cu hquB hqvB hquC hqvC hV hWB hWC hsum hsh hBm hCm hWB_s hWC_s
        omega
    exact b4_c4_q02_12_absurd h13 hk3 hk4 hR hh1 hsumD hWsum h6W_h1
      (by simpa [hqC2] using hWC_s) hmBsq hBm.2.2.1 hBm.2.2.2 hCm.1 hCm.2.1 hCm.2.2.1 hCm.2.2.2
      (Or.inr ⟨hdB3, by simpa [hqB1'] using hWB_s⟩)

end FranklHeightSix
