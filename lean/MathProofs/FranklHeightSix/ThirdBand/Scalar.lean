import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The third band: arithmetic of the exceptional case (`EXCLUDE-NEXT.md`)

The structural lemmas of the exceptional case (`ThirdBand/Exceptional.lean`) reduce it to
integer inequalities in `n` (the universe), `b ≥ 4` (the points outside `E`), `u`, `v` (the
rectangle sides), `d` (the members of `F00` inside `E`), `W` (the total trace of `F00` on `E`),
`W_t` (the total size of `F00`) and `T = 3n + 2 - u - v - d` (the members of
`F10 ∪ F01 ∪ F00` not inside `E`). `hard_case_absurd` shows they are inconsistent for `n ≥ 8`.

* `b = 4`: the averaged bound forces `2uv ≥ n²`, so `6(u + v) > 7(n + 1)`; then every row of
  `F00` outside `E` meets `E` twice and `W ≥ 2n`, against `W ≤ 4n - 2(u + v)`.
* `b ≥ 5`, attached block: `u + v ≤ n - b` and `d ≤ 1` turn the incidence bound into
  `(b - 4)(n + b) ≤ 2`.
* `b ≥ 5`, all-atomic block: the sharper incidence bound gives `4(u + v + d) ≥ 7n - 7`. If
  `u + v > n + 1`, then `W ≥ n + 2d` and `W ≤ 4n - 2(u + v)` give `n ≤ 7`. Otherwise `d ≥ 7` and
  the weight bound `(d - 1)² ≤ W` fails.
-/

namespace FranklHeightSix

/-- Two projection bounds `u ≤ (m - u) 2^{g₁}`, `v ≤ (m - v) 2^{g₂}` with `g₁ + g₂ ≤ 1` give
`6(u + v) ≤ 7m`. -/
theorem proj_sum_le {m u v g₁ g₂ : ℕ} (hu : u ≤ (m - u) * 2 ^ g₁) (hv : v ≤ (m - v) * 2 ^ g₂)
    (hg : g₁ + g₂ ≤ 1) : 6 * (u + v) ≤ 7 * m := by
  have hum : u ≤ m := by
    by_contra h; rw [not_le] at h; rw [Nat.sub_eq_zero_of_le h.le, zero_mul] at hu; omega
  have hvm : v ≤ m := by
    by_contra h; rw [not_le] at h; rw [Nat.sub_eq_zero_of_le h.le, zero_mul] at hv; omega
  rcases Nat.lt_or_ge g₁ 1 with h1 | h1
  · obtain rfl : g₁ = 0 := by omega
    rcases Nat.lt_or_ge g₂ 1 with h2 | h2
    · obtain rfl : g₂ = 0 := by omega
      simp at hu hv; omega
    · obtain rfl : g₂ = 1 := by omega
      simp at hu hv; omega
  · obtain rfl : g₁ = 1 := by omega
    obtain rfl : g₂ = 0 := by omega
    simp at hu hv; omega

/-- With both projection exponents zero, `u + v ≤ m`. -/
theorem proj_sum_le_zero {m u v : ℕ} (hu : u ≤ (m - u) * 2 ^ 0) (hv : v ≤ (m - v) * 2 ^ 0) :
    u + v ≤ m := by
  simp at hu hv; omega

/-- `(n - u)(n - v) ≥ 0`: `n (u + v) ≤ uv + n²`. -/
theorem mul_add_le_of_le {n u v : ℕ} (hu : u ≤ n) (hv : v ≤ n) : n * (u + v) ≤ u * v + n * n := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hv
  have e1 : n * u = (v + q) * u := by rw [← hq]
  have e2 : n * v = (u + p) * v := by rw [← hp]
  have e3 : n * n = (u + p) * (v + q) := by rw [← hp, ← hq]
  nlinarith [Nat.zero_le (p * q)]

/-- `W ≤ 4n - 2(u + v)` from the outer bound `nW + 2uv ≤ 2n²` and `uv ≥ n(u + v - n)`. -/
theorem wout_add_le {n u v W : ℕ} (h8 : 8 ≤ n) (hu : u ≤ n) (hv : v ≤ n)
    (hout : n * W + u * v * 2 ≤ n * n * 2) : W + 2 * (u + v) ≤ 4 * n := by
  have huv := mul_add_le_of_le hu hv
  refine Nat.le_of_mul_le_mul_left (c := n) ?_ (by omega)
  nlinarith

/-- The case `b = 4`: `2uv ≥ n²` forces `6(u + v) > 7(n + 1)`, so `W ≥ 2n`, against
`W ≤ 4n - 2(u + v)`. -/
theorem hard_b4 {n d u v W : ℕ} (h8 : 8 ≤ n)
    (hW : n * (3 * n + 4) + 2 * (u * v) ≤ 2 * (n * n) + 4 * (u * v) + n * 4)
    (hWle : W + 2 * (u + v) ≤ 4 * n) (h2 : 7 * (n + 1) < 6 * (u + v) → 2 * n + d ≤ W) :
    False := by
  have hsq2 : n * n ≤ 2 * (u * v) := by nlinarith
  have hS : 7 * (n + 1) < 6 * (u + v) := by nlinarith [sq_nonneg ((u : ℤ) - v)]
  have := h2 hS
  omega

/-- The attached block with `b ≥ 5`: `s = u + v + d ≤ n - b + 1` turns the incidence bound into
`(b - 4)(n + b) ≤ 2`. -/
theorem hard_attached {n b s : ℕ} (hb5 : 5 ≤ b) (hs : s + b ≤ n + 1)
    (hinc : b * (3 * n + 2) + 2 * s ≤ b * (n + 3) + 2 * (3 * n + 2) + b * s) : False := by
  nlinarith

/-- The all-atomic block with `b ≥ 5`, `S = u + v`. -/
theorem hard_atomic {n b d S W : ℕ} (h8 : 8 ≤ n) (hb5 : 5 ≤ b) (hd : d + b + 1 ≤ n)
    (hWle : W + 2 * S ≤ 4 * n) (h1 : n + 1 < S → n + 2 * d ≤ W) (hsq : (d - 1) ^ 2 ≤ W)
    (hatom : b * (3 * n + 2) + (S + d) ≤ b * (n + 3) + (3 * n + 2) + b * (S + d)) : False := by
  have hA1 : 7 * n ≤ 4 * (S + d) + 7 := by nlinarith
  rcases Nat.lt_or_ge (n + 1) S with hS | hS
  · have := h1 hS; omega
  · have h3n : 3 * n ≤ 4 * d + 11 := by omega
    have hd7 : 7 ≤ d := by omega
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, sq] at hsq
    have : 2 * (k * k) ≤ n + 11 + 4 * k := by omega
    nlinarith

/-- **Arithmetic of the exceptional case** (`EXCLUDE-NEXT.md`, realized exceptional block). -/
theorem hard_case_absurd {n b d u v W Wt T : ℕ} (h8 : 8 ≤ n) (hb : 4 ≤ b) (hd : d + b + 1 ≤ n)
    (hu : u ≤ n) (hv : v ≤ n)
    (hW1 : n * Wt + u * v * 2 ≤ u * v * b + n * n * 2 + n * b) (hW2 : 3 * n + 3 < Wt)
    (hout : n * W + u * v * 2 ≤ n * n * 2)
    (h2 : 7 * (n + 1) < 6 * (u + v) → 2 * n + d ≤ W)
    (h1 : n + 1 < u + v → n + 2 * d ≤ W)
    (hsq : (d - 1) ^ 2 ≤ W)
    (hT : T + (u + v + d) = 3 * n + 2)
    (hinc : (b - 2) * T ≤ b * (n + 3))
    (hsplit : (u + v + b ≤ n ∧ d ≤ 1) ∨ (b - 1) * T ≤ b * (n + 3)) : False := by
  have hWle := wout_add_le h8 hu hv hout
  rcases Nat.lt_or_ge b 5 with hb4 | hb5
  · obtain rfl : b = 4 := by omega
    have := Nat.mul_le_mul_left n (show 3 * n + 4 ≤ Wt by omega)
    exact hard_b4 h8 (by linarith) hWle h2
  · rcases hsplit with ⟨hatt, hd1⟩ | hatom
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
      rw [Nat.add_sub_cancel] at hinc
      refine hard_attached (n := n) (s := u + v + d) hb5 (by omega) ?_
      rw [← hT]
      linarith
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hatom
      refine hard_atomic (S := u + v) h8 hb5 hd hWle h1 hsq ?_
      rw [← hT]
      linarith

end FranklHeightSix
