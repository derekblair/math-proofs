import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incomparable exceptional members: scalar arithmetic

Pure natural-number arithmetic inequalities supporting `Band/Incomparable/Attached.lean` and
`Band/Incomparable/BothAtomic.lean`:
* attached block of size `≥ 5` (all `n`, `k ∈ {3, 4}`);
* both blocks attached (`b, c ∈ {3, 4}`, `n ≥ 13`);
* one attached (`b = 4`) and one of size `3` (`n ≥ 13`, using `m ≥ 5`);
* one attached (`b ∈ {3, 4}`) and one atomic (`c ≥ 4`), for `n ≥ 64`;
* both atomic (not both of size `3`), for `n ≥ 1024`.
-/

namespace FranklHeightSix

theorem incomparable_attached_five_arith {n b k : ℕ} (hb : 5 ≤ b)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (hinc : (b - 2) * (2 * n + b + 2 * k - 2) ≤ b * (n + 1 + k) + 2) : False := by
  set c := b - 5
  have hb_eq : b = c + 5 := by omega
  have hb2 : b - 2 = c + 3 := by omega
  have hterm : 2 * n + b + 2 * k - 2 = 2 * n + c + 2 * k + 3 := by omega
  rw [hb2, hterm, hb_eq] at hinc
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith

theorem incomparable_both_attached_arith {n b c R W PB PC : ℕ} (h13 : 13 ≤ n)
    (hb3 : 3 ≤ b) (hb4 : b ≤ 4) (hc3 : 3 ≤ c) (hc4 : c ≤ 4)
    (hR : R = n + 1 ∨ R = n + 2) (hV : 12 * n + 4 ≤ 3 * W)
    (hW : R * W + 2 * (PB + PC) ≤ b * PB + c * PC + R * R * 2 + R * (b + c))
    (hPB : 4 * PB ≤ (n - b) ^ 2) (hPC : 4 * PC ≤ (n - c) ^ 2) : False := by
  have hPB' : 4 * PB ≤ (n - 3) ^ 2 := hPB.trans (Nat.pow_le_pow_left (by omega) 2)
  have hPC' : 4 * PC ≤ (n - 3) ^ 2 := hPC.trans (Nat.pow_le_pow_left (by omega) 2)
  have hW' : R * W ≤ 2 * PB + 2 * PC + R * R * 2 + 8 * R := by
    have : b * PB ≤ 4 * PB := Nat.mul_le_mul_right PB hb4
    have : c * PC ≤ 4 * PC := Nat.mul_le_mul_right PC hc4
    have : R * (b + c) ≤ 8 * R := by nlinarith [hb4, hc4]
    omega
  set t := n - 3
  have ht : n = t + 3 := by omega
  have hm := Nat.mul_le_mul_left R hV
  rcases hR with rfl | rfl <;> nlinarith [hm, hW', hPB', hPC', h13, ht]

theorem incomparable_attached_three_arith {n R W PB PC : ℕ} (h13 : 13 ≤ n)
    (hR : R = n + 1 ∨ R = n + 2) (hV : 12 * n + 5 ≤ 3 * W)
    (hW : R * W + 2 * (PB + PC) ≤ 4 * PB + 3 * PC + R * R * 2 + R * 7)
    (hPB : 4 * PB ≤ (n - 4) ^ 2) (hpack : PB + PC ≤ R * R) : False := by
  have hW' : R * W ≤ PB + 3 * (R * R) + 7 * R := by omega
  set t := n - 4
  have ht : n = t + 4 := by omega
  have hm := Nat.mul_le_mul_left R hV
  rcases hR with rfl | rfl <;> nlinarith [hm, hW', hPB, h13, ht]

/-- Helper for atomic three-cell incidence: `(c - 1) * T ≤ c * A + 1` gives
`m * T ≤ (m + 1) * A + 1` whenever `m ≤ c - 1` and `1 ≤ c`. -/
theorem atomic_agg_mono {c m T A : ℕ} (hc : 1 ≤ c) (hm : m ≤ c - 1)
    (h : (c - 1) * T ≤ c * A + 1) : m * T ≤ (m + 1) * A + 1 := by
  by_cases hTA : T ≤ A
  · have : m * T ≤ m * A := Nat.mul_le_mul_left m hTA
    nlinarith
  · have h1 : (c - 1) * (T - A) ≤ A + 1 := by
      have hmul : (c - 1) * T = (c - 1) * (T - A) + (c - 1) * A := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hA : c * A = (c - 1) * A + A := by
        conv_lhs => rw [show c = (c - 1) + 1 by omega]
        rw [Nat.add_mul, one_mul]
      omega
    have h2 : m * (T - A) ≤ A + 1 := (Nat.mul_le_mul_right (T - A) hm).trans h1
    have hmul : m * T = m * (T - A) + m * A := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    nlinarith

theorem incomparable_one_attached_c5_arith {n k R r c dC uC vC : ℕ}
    (h64 : 64 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hc5 : 5 ≤ c) (hsq : 2 * (dC - 1) ^ 2 ≤ 5 * R + 8)
    (hu : uC ≤ r) (hv : vC ≤ r) (hd : dC ≤ n + 1)
    (hinc : (c - 1) * (r - uC + (r - vC) + (n + 1 - dC)) ≤ c * (n + 1 + k) + 1) :
    22 * r < 15 * (uC + vC) := by
  have h4 := atomic_agg_mono (m := 4) (by omega) (by omega) hinc
  have hlin : 7 * n + 3 * k - 10 ≤ 4 * (uC + vC + dC) := by omega
  by_contra hle
  have h60 : 17 * n - 43 * k - 122 ≤ 60 * (dC - 1) := by omega
  set a := 17 * n - 43 * k - 122
  have ha : a + 43 * k + 122 = 17 * n := by omega
  have hsq2 : a ^ 2 ≤ (60 * (dC - 1)) ^ 2 := Nat.pow_le_pow_left h60 2
  have h3600 : (60 * (dC - 1)) ^ 2 = 3600 * (dC - 1) ^ 2 := by ring
  set t := n - 64
  have ht : n = t + 64 := by omega
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
    nlinarith [hsq, hsq2, h3600, ha, ht, hR]

theorem incomparable_one_attached_c4_arith {n k R r b W PB PC : ℕ}
    (h64 : 64 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb3 : 3 ≤ b) (hb4 : b ≤ 4) (hV : 12 * n + 4 ≤ 3 * W)
    (hW : R * W + 2 * (PB + PC) ≤ b * PB + 4 * PC + R * R * 2 + R * (b + 4))
    (hPB : 4 * PB ≤ (n - b) ^ 2) : 8 * (r * r) < 15 * PC := by
  have hPB2 : 4 * ((b - 2) * PB) ≤ 2 * (n - 4) ^ 2 := by
    rcases (show b = 3 ∨ b = 4 by omega) with rfl | rfl
    · have : (n - 3) ^ 2 ≤ 2 * (n - 4) ^ 2 := by
        set t := n - 4
        have ht60 : 60 ≤ t := by omega
        have : n - 3 = t + 1 := by omega
        rw [this]; nlinarith [ht60]
      nlinarith
    · nlinarith
  have hW' : R * W ≤ (b - 2) * PB + 2 * PC + 2 * (R * R) + 8 * R := by
    have h1 : b * PB = (b - 2) * PB + 2 * PB := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : R * (b + 4) ≤ 8 * R := by nlinarith
    omega
  set t := n - 64
  have ht : n = t + 64 := by omega
  have ht4 : n - 4 = t + 60 := by omega
  rw [ht4] at hPB2
  have hm := Nat.mul_le_mul_left R hV
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
    nlinarith [hm, hW', hPB2, ht, hR, hr]

theorem incomparable_one_attached_wout_arith {n k R dC WC : ℕ}
    (h64 : 64 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k)
    (hWC : 2 * WC ≤ 5 * R + 8) (hsq : (dC - 1) ^ 2 ≤ WC)
    (hlow : 3 * dC + 4 * (n + 1 - dC) ≤ WC) (hd : dC ≤ n + 1) : False := by
  have hd_lb : 3 * n - 5 * k + 10 ≤ 2 * dC := by omega
  set a := 3 * n - 5 * k + 8
  have ha : a + 5 * k = 3 * n + 8 := by omega
  have hle : a ≤ 2 * (dC - 1) := by omega
  have hsq2 : a ^ 2 ≤ (2 * (dC - 1)) ^ 2 := Nat.pow_le_pow_left hle 2
  have h4 : (2 * (dC - 1)) ^ 2 = 4 * (dC - 1) ^ 2 := by ring
  set t := n - 64
  have ht : n = t + 64 := by omega
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
    nlinarith [hWC, hsq, hsq2, h4, ha, ht, hR]

/-! ### Both atomic (`n ≥ 1024`) -/

theorem both_atomic_dsum_arith {n k R r b c SB SC dB dC : ℕ}
    (hb3 : 3 ≤ b) (hc3 : 3 ≤ c) (h4 : 4 ≤ b ∨ 4 ≤ c)
    (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hpack : SB + SC ≤ 3 * R) (hSB : SB ≤ 2 * r) (hSC : SC ≤ 2 * r)
    (hdB : dB ≤ n + 1) (hdC : dC ≤ n + 1)
    (hincB : (b - 1) * (2 * r - SB + (n + 1 - dB)) ≤ b * (n + 1 + k) + 1)
    (hincC : (c - 1) * (2 * r - SC + (n + 1 - dC)) ≤ c * (n + 1 + k) + 1) :
    n + 2 ≤ 6 * (dB + dC) + 11 * k := by
  rcases h4 with hb4 | hc4
  · have hB := atomic_agg_mono (m := 3) (by omega) (by omega) hincB
    have hC := atomic_agg_mono (m := 2) (by omega) (by omega) hincC
    omega
  · have hB := atomic_agg_mono (m := 2) (by omega) (by omega) hincB
    have hC := atomic_agg_mono (m := 3) (by omega) (by omega) hincC
    omega

theorem both_atomic_top_meets_arith {n k R dB : ℕ}
    (h1024 : 1024 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k)
    (hdsum : n + 2 ≤ 6 * (dB + dB) + 11 * k) (hsq : (dB - 1) ^ 2 ≤ 2 * R) : False := by
  have h1 : n - 11 * k - 10 ≤ 12 * (dB - 1) := by omega
  set a := n - 11 * k - 10
  have ha : a + 11 * k + 10 = n := by omega
  have hsq2 : a ^ 2 ≤ (12 * (dB - 1)) ^ 2 := Nat.pow_le_pow_left h1 2
  have h144 : (12 * (dB - 1)) ^ 2 = 144 * (dB - 1) ^ 2 := by ring
  set t := n - 1024
  have ht : n = t + 1024 := by omega
  nlinarith [hsq, hsq2, h144, ha, ht, hR, hk4]

theorem both_atomic_dC_ub_arith {n k R dB dC I : ℕ}
    (h1024 : 1024 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k)
    (hdsum : n + 2 ≤ 6 * (dB + dC) + 11 * k) (hle : dC ≤ dB)
    (hI : I * (dB + dC - 3) ≤ 2 * R) (hprod : (dB - I) * (dC - I) ≤ n + 1) :
    dC ≤ 29 := by
  have hI13 : I ≤ 13 := by
    by_contra hgt
    have h14 : 14 * (dB + dC - 3) ≤ 2 * R := (Nat.mul_le_mul_right _ (by omega)).trans hI
    omega
  by_contra hgt
  have h17 : 17 ≤ dC - I := by omega
  have hmul : (dB - I) * 17 ≤ n + 1 := (Nat.mul_le_mul_left _ h17).trans hprod
  omega

theorem both_atomic_c_lb_arith {n k R c dB dC : ℕ}
    (h1024 : 1024 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k)
    (hdsum : n + 2 ≤ 6 * (dB + dC) + 11 * k) (hdC : dC ≤ 29)
    (hsq : (dB - 1) ^ 2 ≤ c * (R + 1)) :
    n ≤ 78 * (c - 1) ∧ n + 2 + k ≤ 79 * (c - 1) := by
  have hdB8 : n ≤ 8 * dB := by omega
  have h78 : n ≤ 78 * (c - 1) := by
    by_contra hlt
    have hc_ub : 78 * c ≤ n + 77 := by omega
    have h1 : n - 8 ≤ 8 * (dB - 1) := by omega
    set a := n - 8
    have ha : a + 8 = n := by omega
    have hsq2 : a ^ 2 ≤ (8 * (dB - 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    have h64 : (8 * (dB - 1)) ^ 2 = 64 * (dB - 1) ^ 2 := by ring
    have hmul : 78 * a ^ 2 ≤ 64 * (n + 77) * (R + 1) := by
      have hm0 : a ^ 2 ≤ 64 * (c * (R + 1)) :=
        hsq2.trans (by rw [h64]; exact Nat.mul_le_mul_left 64 hsq)
      have hm1 := Nat.mul_le_mul_left 78 hm0
      have hm2 := Nat.mul_le_mul_right (R + 1) hc_ub
      nlinarith [hm1, hm2]
    set t := n - 1024
    have ht : n = t + 1024 := by omega
    nlinarith [hmul, ha, ht, hR, hk4]
  exact ⟨h78, by omega⟩

theorem both_atomic_finish_arith {n k R r b c SB SC dB dC uC O : ℕ}
    (h1024 : 1024 ≤ n) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hR : R + 2 = n + k) (hr : r + 1 = n + k)
    (hb3 : 3 ≤ b) (hc3 : 3 ≤ c) (hdC : dC ≤ 29) (hc79 : n + 2 + k ≤ 79 * (c - 1))
    (hpack : SB + SC ≤ 3 * R) (hSB : SB ≤ 2 * r) (hSC : SC ≤ 2 * r)
    (hdB : dB ≤ n + 1) (hdC_le : dC ≤ n + 1)
    (hincB : (b - 1) * (2 * r - SB + (n + 1 - dB)) ≤ b * (n + 1 + k) + 1)
    (hincC : (c - 1) * (2 * r - SC + (n + 1 - dC)) ≤ c * (n + 1 + k) + 1)
    (huC : uC ≤ r)
    (hcapC : (c - 1) * (r - uC + (n + 1 - dC)) ≤ c * r)
    (hO : (dB - 1) * O ≤ 2 * R) (hjoin : dB ≤ (r - uC) + 2 + O) : False := by
  have hB2 := atomic_agg_mono (m := 2) (by omega) (by omega) hincB
  have hC1 : 2 * r - SC + (n + 1 - dC) ≤ n + 1 + k + 79 := by
    by_contra hgt
    have hmul : (c - 1) * (n + 1 + k + 80) ≤ (c - 1) * (2 * r - SC + (n + 1 - dC)) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsplit : c * (n + 1 + k) = (c - 1) * (n + 1 + k) + (n + 1 + k) := by
      conv_lhs => rw [show c = (c - 1) + 1 by omega]
      rw [Nat.add_mul, one_mul]
    have hc1 : 1 ≤ c - 1 := by omega
    nlinarith [hmul, hincC, hsplit, hc79, hc1]
  have hdB3 : n ≤ 3 * dB := by omega
  have hO6 : O ≤ 6 := by
    by_contra hgt
    have h7 : (dB - 1) * 7 ≤ 2 * R := (Nat.mul_le_mul_left _ (by omega)).trans hO
    omega
  have hru : r - uC ≤ 110 := by
    by_contra hgt
    have hmul : (c - 1) * (111 + (n + 1 - dC)) ≤ (c - 1) * (r - uC + (n + 1 - dC)) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsplit : c * r = (c - 1) * r + r := by
      conv_lhs => rw [show c = (c - 1) + 1 by omega]
      rw [Nat.add_mul, one_mul]
    have hr79 : r ≤ 79 * (c - 1) := by omega
    have hm2 : (c - 1) * r + (c - 1) * 80 ≤ (c - 1) * (111 + (n + 1 - dC)) := by
      have h1 := Nat.mul_le_mul_left (c - 1) (show r + 80 ≤ 111 + (n + 1 - dC) by omega)
      rwa [Nat.mul_add] at h1
    have hfin : (c - 1) * r + (c - 1) * 80 ≤ (c - 1) * r + r :=
      (hm2.trans hmul).trans (hcapC.trans_eq hsplit)
    omega
  omega

end FranklHeightSix
