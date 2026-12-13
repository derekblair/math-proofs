import MathProofs.FranklHeightSix.Band.Incomparable.Scalar

/-!
# Incomparable one-attached exclusion: scalar arithmetic (`n ≥ 13`)

Pure natural-number arithmetic refuting the incomparable one-attached case (`b ∈ {3, 4}`, `c ≥ 4`,
`B` attached, `C` atomic) for every `n ≥ 13` and `k ∈ {3, 4}`, with no finite check.

The key observation over `Band/Incomparable/Scalar.lean` is retaining the `2 P_C` term in
`R W_out(C) + 2(P_B + P_C) ≤ b P_B + 2 R² + b R` and combining `max((d_C - 1)², 3 d_C)` with the
five-level projection quota `projQ r u_C + projQ r v_C`:
* if `q₁ + q₂ ≥ 3`, then `3(n + 1) ≤ W_out(C)` already contradicts the `W_out(C)` ceiling for all
  `n ≥ 13` (`one_attached_g3_arith`);
* if `q₁ + q₂ ≤ 2` (WLOG `q₁ ≤ q₂`), all four pairs `(0,0)`, `(0,1)`, `(0,2)`, `(1,1)` are
  refuted for `c = 4` (`one_attached_c4_arith`) and `c ≥ 5` (`one_attached_c5_arith`) for all
  `n ≥ 13`.
-/

namespace FranklHeightSix

/-- Monotonicity of two-cell atomic incidence: `(c - 1) * T ≤ c * r` implies `m * T ≤ (m + 1) * r`
for `m ≤ c - 1`. -/
theorem atomic_two_mono {c m T r : ℕ} (hc : 1 ≤ c) (hm : m ≤ c - 1)
    (h : (c - 1) * T ≤ c * r) : m * T ≤ (m + 1) * r := by
  by_cases hTr : T ≤ r
  · have := Nat.mul_le_mul_left m hTr; nlinarith
  · have h1 : (c - 1) * (T - r) ≤ r := by
      have hmul : (c - 1) * T = (c - 1) * (T - r) + (c - 1) * r := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hr : c * r = (c - 1) * r + r := by
        conv_lhs => rw [show c = (c - 1) + 1 by omega]
        rw [Nat.add_mul, one_mul]
      omega
    have h2 : m * (T - r) ≤ r := (Nat.mul_le_mul_right (T - r) hm).trans h1
    have hmul : m * T = m * (T - r) + m * r := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    nlinarith

/-- Uniform ceiling `4 R W_out(C) + 8 P_C ≤ 8 R² + 2(n - 4)² + 16 R` for `b ∈ {3, 4}`. -/
theorem one_attached_wout_upper {n b R PB PC WC : ℕ} (h13 : 13 ≤ n) (hb3 : 3 ≤ b) (hb4 : b ≤ 4)
    (hPB : 4 * PB ≤ (n - b) ^ 2)
    (hWC : R * WC + 2 * (PB + PC) ≤ b * PB + R * R * 2 + R * b) :
    4 * (R * WC) + 8 * PC ≤ 8 * (R * R) + 2 * (n - 4) ^ 2 + 16 * R := by
  have h1 : 4 * ((b - 2) * PB) ≤ 2 * (n - 4) ^ 2 := by
    rcases (show b = 3 ∨ b = 4 by omega) with rfl | rfl
    · have : (n - 3) ^ 2 ≤ 2 * (n - 4) ^ 2 := by
        set t := n - 4
        have ht : 9 ≤ t := by omega
        have heq : n - 3 = t + 1 := by omega
        rw [heq]; nlinarith [ht]
      nlinarith
    · nlinarith
  have h2 : R * WC + 2 * PC ≤ (b - 2) * PB + 2 * (R * R) + 4 * R := by
    have hsplit : b * PB = (b - 2) * PB + 2 * PB := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hRb : R * b ≤ 4 * R := by nlinarith
    omega
  nlinarith [h1, h2]

/-- Total quota at least three is impossible for all `n ≥ 13`. -/
theorem one_attached_g3_arith {n k R b PB PC WC : ℕ} (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (hR : R + 2 = n + k) (hb3 : 3 ≤ b) (hb4 : b ≤ 4)
    (hPB : 4 * PB ≤ (n - b) ^ 2)
    (hWC : R * WC + 2 * (PB + PC) ≤ b * PB + R * R * 2 + R * b)
    (h3D : 3 * (n + 1) ≤ WC) : False := by
  have hup := one_attached_wout_upper h13 hb3 hb4 hPB hWC
  set t := n - 13
  have ht : n = t + 13 := by omega
  have ht4 : n - 4 = t + 9 := by omega
  rw [ht4] at hup
  have hm := Nat.mul_le_mul_left R h3D
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith [hup, hm, ht, hR]

/-- Refutation of `c = 4` and `q₁ + q₂ ≤ 2` (`n ≥ 13`). -/
theorem one_attached_c4_arith {n k R r b PB W WC uC vC dC q₁ q₂ : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb3 : 3 ≤ b) (hb4 : b ≤ 4) (hPB : 4 * PB ≤ (n - b) ^ 2)
    (hV : 12 * n + 5 ≤ 3 * W)
    (hW : R * W + 2 * (PB + uC * vC) ≤ b * PB + 4 * (uC * vC) + R * R * 2 + R * (b + 4))
    (hWC : R * WC + 2 * (PB + uC * vC) ≤ b * PB + R * R * 2 + R * b)
    (hd : dC ≤ n + 1)
    (hlow : max ((dC - 1) ^ 2) (3 * dC) + (n + 1 - dC) * (q₁ + q₂) ≤ WC)
    (hqle : q₁ ≤ q₂) (hq2 : q₁ + q₂ ≤ 2)
    (hqu : (q₁ = 0 → 2 * uC ≤ r) ∧ (q₁ = 1 → r < 2 * uC ∧ 3 * uC ≤ 2 * r))
    (hqv : (q₂ = 0 → 2 * vC ≤ r) ∧ (q₂ = 1 → r < 2 * vC ∧ 3 * vC ≤ 2 * r) ∧
      (q₂ = 2 → 2 * r < 3 * vC ∧ 5 * vC ≤ 4 * r)) : False := by
  have hup := one_attached_wout_upper h13 hb3 hb4 hPB hWC
  have hW_lb : 4 * R * (12 * n + 5) ≤ 24 * (R * R) + 6 * (n - 4) ^ 2 + 24 * (uC * vC) + 96 * R := by
    have hPB2 : 4 * ((b - 2) * PB) ≤ 2 * (n - 4) ^ 2 := by
      rcases (show b = 3 ∨ b = 4 by omega) with rfl | rfl
      · have hsq3 : (n - 3) ^ 2 ≤ 2 * (n - 4) ^ 2 := by
          have ht9 : 9 ≤ n - 4 := by omega
          rw [show n - 3 = (n - 4) + 1 by omega]; nlinarith only [ht9]
        nlinarith only [hPB, hsq3]
      · nlinarith only [hPB]
    have hW' : R * W ≤ (b - 2) * PB + 2 * (uC * vC) + 2 * (R * R) + 8 * R := by
      have hsplit : b * PB = (b - 2) * PB + 2 * PB := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hRb : R * (b + 4) ≤ 8 * R := by nlinarith only [hb4]
      omega
    have hm := Nat.mul_le_mul_left R hV
    nlinarith only [hm, hW', hPB2]
  have h3d : 3 * dC + (n + 1 - dC) * (q₁ + q₂) ≤ WC :=
    (Nat.add_le_add_right (le_max_right _ _) _).trans hlow
  set t := n - 13
  have ht : n = t + 13 := by omega
  have ht4 : n - 4 = t + 9 := by omega
  rw [ht4] at hup hW_lb
  have hcases : (q₁ = 0 ∧ q₂ = 0) ∨ (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 0 ∧ q₂ = 2) ∨ (q₁ = 1 ∧ q₂ = 1) := by
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hu0 := hqu.1 rfl
    have hv0 := hqv.1 rfl
    have hPC : 4 * (uC * vC) ≤ r * r := by nlinarith only [hu0, hv0]
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith only [hW_lb, hPC, ht, hR, hr]
  · have hu0 := hqu.1 rfl
    have hv1 := (hqv.2.1 rfl).2
    have hPC : 3 * (uC * vC) ≤ r * r := by nlinarith only [hu0, hv1]
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith only [hW_lb, hPC, ht, hR, hr]
  · have hWC2 : 2 * (n + 1) ≤ WC := by omega
    have h12 : 12 * (R * WC) + 4 * R * (12 * n + 5) ≤
        48 * (R * R) + 12 * (t + 9) ^ 2 + 144 * R := by nlinarith only [hup, hW_lb]
    have hm := Nat.mul_le_mul_left R hWC2
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith only [h12, hm, ht, hR]
  · have hWC2 : 2 * (n + 1) ≤ WC := by omega
    have h12 : 12 * (R * WC) + 4 * R * (12 * n + 5) ≤
        48 * (R * R) + 12 * (t + 9) ^ 2 + 144 * R := by nlinarith only [hup, hW_lb]
    have hm := Nat.mul_le_mul_left R hWC2
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith only [h12, hm, ht, hR]

/-- Subcase `(0, 1)` of `one_attached_c5_arith`. -/
theorem one_attached_c5_01 {n k R r b c PB WC uC vC dC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb3 : 3 ≤ b) (hb4 : b ≤ 4) (hc5 : 5 ≤ c) (hPB : 4 * PB ≤ (n - b) ^ 2)
    (hWC : R * WC + 2 * (PB + uC * vC) ≤ b * PB + R * R * 2 + R * b)
    (hu : uC ≤ r) (hv : vC ≤ r) (hd : dC ≤ n + 1)
    (hinc : (c - 1) * (r - uC + (r - vC) + (n + 1 - dC)) ≤ c * (n + 1 + k) + 1)
    (hcapU : (c - 1) * (r - uC + (n + 1 - dC)) ≤ c * r)
    (hsq : (dC - 1) ^ 2 + (n + 1 - dC) ≤ WC)
    (hu0 : 2 * uC ≤ r) (hv1 : r < 2 * vC ∧ 3 * vC ≤ 2 * r) : False := by
  have hup := one_attached_wout_upper h13 hb3 hb4 hPB hWC
  have h4 := atomic_agg_mono (m := 4) (by omega) (by omega) hinc
  have h4u := atomic_two_mono (m := 4) (by omega) (by omega) hcapU
  by_cases hbig : 4 * (n + 1 - dC) ≤ r
  · obtain ⟨a, ha⟩ : ∃ a, a + k = 3 * n + 1 := ⟨3 * n - k + 1, by omega⟩
    have hsq2 : a ^ 2 ≤ 16 * (dC - 1) ^ 2 := by
      have := Nat.pow_le_pow_left (show a ≤ 4 * (dC - 1) by omega) 2; linarith
    have hm0 := Nat.mul_le_mul_left R (show (dC - 1) ^ 2 ≤ WC by omega)
    obtain ⟨t, ht⟩ : ∃ t, n = t + 13 := ⟨n - 13, by omega⟩
    have ht4 : n - 4 = t + 9 := by omega
    rw [ht4] at hup
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hup, hm0, hsq2, ha, ht, hR]
  · obtain ⟨u0, hu0_def⟩ : ∃ u0, u0 = 4 * (n + 1 - dC) - r := ⟨_, rfl⟩
    obtain ⟨d1, hd1_def⟩ : ∃ d1, d1 = dC - 1 := ⟨_, rfl⟩
    obtain ⟨nd, hnd_def⟩ : ∃ nd, nd = n - d1 := ⟨_, rfl⟩
    have h8PC : u0 * r ≤ 8 * (uC * vC) := by
      have h1 : u0 ≤ 4 * uC := by omega
      have h2 : r ≤ 2 * vC := by omega
      have := Nat.mul_le_mul h1 h2; linarith
    have hsq' : d1 ^ 2 + nd ≤ WC := by
      have h1 : n + 1 - dC = nd := by omega
      rw [← hd1_def, h1] at hsq; exact hsq
    have hm' := Nat.mul_le_mul_left R hsq'
    have hnd_eq : nd + d1 = n := by omega
    rcases (show n = 13 ∨ n = 14 ∨ n = 15 ∨ 16 ≤ n by omega) with rfl | rfl | rfl | h16
    · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
      · have hd5 : 5 ≤ d1 := by omega
        have hu0_eq : u0 + 4 * d1 = 37 := by omega
        have hR' : R = 14 := by omega
        have hr' : r = 15 := by omega
        rw [hR'] at hup hm'; rw [hr'] at h8PC
        nlinarith only [hup, hm', h8PC, hd5, hu0_eq, hnd_eq]
      · have hd5 : 5 ≤ d1 := by omega
        have hu0_eq : u0 + 4 * d1 = 36 := by omega
        have hR' : R = 15 := by omega
        have hr' : r = 16 := by omega
        rw [hR'] at hup hm'; rw [hr'] at h8PC
        nlinarith only [hup, hm', h8PC, hd5, hu0_eq, hnd_eq]
    · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
      · have hd5 : 5 ≤ d1 := by omega
        have hu0_eq : u0 + 4 * d1 = 40 := by omega
        have hR' : R = 15 := by omega
        have hr' : r = 16 := by omega
        rw [hR'] at hup hm'; rw [hr'] at h8PC
        nlinarith only [hup, hm', h8PC, hd5, hu0_eq, hnd_eq]
      · have hR' : R = 16 := by omega
        have hr' : r = 17 := by omega
        rw [hR'] at hup hm'
        rcases (show d1 = 5 ∨ 6 ≤ d1 by omega) with rfl | hd6
        · have hPC : 45 ≤ uC * vC :=
            Nat.mul_le_mul (show 5 ≤ uC by omega) (show 9 ≤ vC by omega)
          nlinarith only [hup, hm', hPC, hnd_eq]
        · nlinarith only [hup, hm', hd6, hnd_eq]
    · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
      · have hd6 : 6 ≤ d1 := by omega
        have hu0_eq : u0 + 4 * d1 = 43 := by omega
        have hR' : R = 16 := by omega
        have hr' : r = 17 := by omega
        rw [hR'] at hup hm'; rw [hr'] at h8PC
        nlinarith only [hup, hm', h8PC, hd6, hu0_eq, hnd_eq]
      · have hR' : R = 17 := by omega
        have hr' : r = 18 := by omega
        rw [hR'] at hup hm'
        rcases (show d1 = 5 ∨ 6 ≤ d1 by omega) with rfl | hd6
        · have hPC : 60 ≤ uC * vC :=
            Nat.mul_le_mul (show 6 ≤ uC by omega) (show 10 ≤ vC by omega)
          nlinarith only [hup, hm', hPC, hnd_eq]
        · nlinarith only [hup, hm', hd6, hnd_eq]
    · obtain ⟨s, hs⟩ : ∃ s, n = s + 16 := ⟨n - 16, by omega⟩
      obtain ⟨a, ha_def⟩ : ∃ a, a = 7 * n - 5 * k - 28 := ⟨_, rfl⟩
      obtain ⟨m, hm_eq⟩ : ∃ m, 12 * d1 = a + m := ⟨12 * d1 - a, by omega⟩
      have h144 : 144 * d1 ^ 2 = (a + m) ^ 2 := by
        have : (12 * d1) ^ 2 = (a + m) ^ 2 := congrArg (· ^ 2) hm_eq; linarith
      have hup_s : 4 * (R * WC) + 8 * (uC * vC) ≤ 8 * (R * R) + 2 * (s + 12) ^ 2 + 16 * R := by
        have : n - 4 = s + 12 := by omega
        rwa [this] at hup
      have hcomb : 4 * R * ((a + m) ^ 2 + 144 * nd) + 144 * (u0 * r) ≤
          144 * (8 * (R * R) + 2 * (s + 12) ^ 2 + 16 * R) := by
        have h1 := Nat.mul_le_mul_left 144 hm'
        have h2 := Nat.mul_le_mul_left 144 hup_s
        have h3 := Nat.mul_le_mul_left 144 h8PC
        nlinarith only [h1, h2, h3, h144]
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
      · have ha : a = 7 * s + 69 := by omega
        have hu0_eq : u0 + 4 * d1 = 3 * s + 46 := by omega
        nlinarith only [hcomb, hm_eq, ha, hu0_eq, hnd_eq, hs, hR, hr]
      · have ha : a = 7 * s + 64 := by omega
        have hu0_eq : u0 + 4 * d1 = 3 * s + 45 := by omega
        nlinarith only [hcomb, hm_eq, ha, hu0_eq, hnd_eq, hs, hR, hr]

/-- Subcase `(0, 2)` of `one_attached_c5_arith`. -/
theorem one_attached_c5_02 {n k R r b c PB WC uC vC dC : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb3 : 3 ≤ b) (hb4 : b ≤ 4) (hc5 : 5 ≤ c) (hPB : 4 * PB ≤ (n - b) ^ 2)
    (hWC : R * WC + 2 * (PB + uC * vC) ≤ b * PB + R * R * 2 + R * b)
    (hu : uC ≤ r) (hd : dC ≤ n + 1)
    (hcapU : (c - 1) * (r - uC + (n + 1 - dC)) ≤ c * r)
    (hsq : (dC - 1) ^ 2 + (n + 1 - dC) * 2 ≤ WC)
    (h3d : 3 * dC + (n + 1 - dC) * 2 ≤ WC)
    (hv2 : 2 * r < 3 * vC) : False := by
  have hup := one_attached_wout_upper h13 hb3 hb4 hPB hWC
  have h4u := atomic_two_mono (m := 4) (by omega) (by omega) hcapU
  obtain ⟨t, ht⟩ : ∃ t, n = t + 13 := ⟨n - 13, by omega⟩
  have ht4 : n - 4 = t + 9 := by omega
  rw [ht4] at hup
  by_cases hbig : 4 * (n + 1 - dC) ≤ r
  · obtain ⟨a, ha⟩ : ∃ a, a + k = 3 * n + 1 := ⟨3 * n - k + 1, by omega⟩
    have hsq2 : a ^ 2 ≤ 16 * (dC - 1) ^ 2 := by
      have := Nat.pow_le_pow_left (show a ≤ 4 * (dC - 1) by omega) 2; linarith
    have hm0 := Nat.mul_le_mul_left R (show (dC - 1) ^ 2 ≤ WC by omega)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hup, hm0, hsq2, ha, ht, hR]
  · obtain ⟨u0, hu0_def⟩ : ∃ u0, u0 = 4 * (n + 1 - dC) - r := ⟨_, rfl⟩
    have h6PC : u0 * r ≤ 6 * (uC * vC) := by
      have h1 : u0 ≤ 4 * uC := by omega
      have h2 : 2 * r ≤ 3 * vC := by omega
      have := Nat.mul_le_mul h1 h2; linarith
    have hcomb : 12 * (R * WC) + 4 * (u0 * r) ≤ 24 * (R * R) + 6 * (t + 9) ^ 2 + 48 * R := by
      nlinarith only [hup, h6PC]
    by_cases hd4 : dC ≤ 4
    · have hm3 := Nat.mul_le_mul_left R (show 2 * (n + 1) + dC ≤ WC by omega)
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
      · have hu0_eq : u0 + 4 * dC = 3 * t + 41 := by omega
        nlinarith only [hcomb, hm3, hd4, hu0_eq, ht, hR, hr]
      · have hu0_eq : u0 + 4 * dC = 3 * t + 40 := by omega
        nlinarith only [hcomb, hm3, hd4, hu0_eq, ht, hR, hr]
    · obtain ⟨d1, hd1_def⟩ : ∃ d1, d1 = dC - 1 := ⟨_, rfl⟩
      obtain ⟨nd, hnd_def⟩ : ∃ nd, nd = n - d1 := ⟨_, rfl⟩
      have hd1_ge : 4 ≤ d1 := by omega
      have hsq' : d1 ^ 2 + 2 * nd ≤ WC := by
        have h1 : n + 1 - dC = nd := by omega
        rw [← hd1_def, h1] at hsq; linarith
      have hmsq := Nat.mul_le_mul_left R hsq'
      have hnd_eq : nd + d1 = n := by omega
      obtain ⟨m, hm_eq⟩ : ∃ m, d1 = m + 4 := ⟨d1 - 4, by omega⟩
      have hmsq' : R * (16 + 8 * m + 2 * nd) ≤ R * WC := by
        have hlin : 16 + 8 * m ≤ d1 ^ 2 := by nlinarith only [hm_eq]
        exact (Nat.mul_le_mul_left R (by omega)).trans hmsq
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
      · have hu0_eq : u0 + 4 * d1 = 3 * t + 37 := by omega
        nlinarith only [hcomb, hmsq', hm_eq, hu0_eq, hnd_eq, ht, hR, hr]
      · have hu0_eq : u0 + 4 * d1 = 3 * t + 36 := by omega
        nlinarith only [hcomb, hmsq', hm_eq, hu0_eq, hnd_eq, ht, hR, hr]

/-- Refutation of `c ≥ 5` and `q₁ + q₂ ≤ 2` (`n ≥ 13`). -/
theorem one_attached_c5_arith {n k R r b c PB WC uC vC dC q₁ q₂ : ℕ}
    (h13 : 13 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb3 : 3 ≤ b) (hb4 : b ≤ 4) (hc5 : 5 ≤ c) (hPB : 4 * PB ≤ (n - b) ^ 2)
    (hWC : R * WC + 2 * (PB + uC * vC) ≤ b * PB + R * R * 2 + R * b)
    (hu : uC ≤ r) (hv : vC ≤ r) (hd : dC ≤ n + 1)
    (hinc : (c - 1) * (r - uC + (r - vC) + (n + 1 - dC)) ≤ c * (n + 1 + k) + 1)
    (hcapU : (c - 1) * (r - uC + (n + 1 - dC)) ≤ c * r)
    (hlow : max ((dC - 1) ^ 2) (3 * dC) + (n + 1 - dC) * (q₁ + q₂) ≤ WC)
    (hqle : q₁ ≤ q₂) (hq2 : q₁ + q₂ ≤ 2)
    (hqu : (q₁ = 0 → 2 * uC ≤ r) ∧ (q₁ = 1 → r < 2 * uC ∧ 3 * uC ≤ 2 * r))
    (hqv : (q₂ = 0 → 2 * vC ≤ r) ∧ (q₂ = 1 → r < 2 * vC ∧ 3 * vC ≤ 2 * r) ∧
      (q₂ = 2 → 2 * r < 3 * vC ∧ 5 * vC ≤ 4 * r)) : False := by
  have hup := one_attached_wout_upper h13 hb3 hb4 hPB hWC
  have h4 := atomic_agg_mono (m := 4) (by omega) (by omega) hinc
  have hsq : (dC - 1) ^ 2 + (n + 1 - dC) * (q₁ + q₂) ≤ WC :=
    (Nat.add_le_add_right (le_max_left _ _) _).trans hlow
  have h3d : 3 * dC + (n + 1 - dC) * (q₁ + q₂) ≤ WC :=
    (Nat.add_le_add_right (le_max_right _ _) _).trans hlow
  obtain ⟨t, ht⟩ : ∃ t, n = t + 13 := ⟨n - 13, by omega⟩
  have ht4 : n - 4 = t + 9 := by omega
  rw [ht4] at hup
  have hcases : (q₁ = 0 ∧ q₂ = 0) ∨ (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 0 ∧ q₂ = 2) ∨ (q₁ = 1 ∧ q₂ = 1) := by
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hu0 := hqu.1 rfl
    have hv0 := hqv.1 rfl
    obtain ⟨a, ha⟩ : ∃ a, a + k + 10 = 3 * n := ⟨3 * n - k - 10, by omega⟩
    have hsq2 : a ^ 2 ≤ 16 * (dC - 1) ^ 2 := by
      have := Nat.pow_le_pow_left (show a ≤ 4 * (dC - 1) by omega) 2; linarith
    have hm := Nat.mul_le_mul_left R (show (dC - 1) ^ 2 ≤ WC by omega)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hup, hm, hsq2, ha, ht, hR]
  · exact one_attached_c5_01 h13 hk3 hk4 hR hr hb3 hb4 hc5 hPB hWC hu hv hd hinc hcapU
      (by simpa using hsq) (hqu.1 rfl) (hqv.2.1 rfl)
  · exact one_attached_c5_02 h13 hk3 hk4 hR hr hb3 hb4 hc5 hPB hWC hu hd hcapU
      (by simpa using hsq) (by simpa using h3d) (hqv.2.2 rfl).1
  · have hu1 := (hqu.2 rfl).1
    have hv1 := (hqv.2.1 rfl).1
    have h4PC : (r + 1) ^ 2 ≤ 4 * (uC * vC) := by
      have h1 : r + 1 ≤ 2 * uC := by omega
      have h2 : r + 1 ≤ 2 * vC := by omega
      have := Nat.mul_le_mul h1 h2; linarith
    have hm := Nat.mul_le_mul_left R (show 2 * (n + 1) ≤ WC by omega)
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
      nlinarith only [hup, hm, h4PC, ht, hR, hr]

end FranklHeightSix
