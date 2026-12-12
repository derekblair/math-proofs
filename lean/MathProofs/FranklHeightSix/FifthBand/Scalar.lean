import MathProofs.FranklHeightSix.FourthBand.Scalar

/-!
# The fifth band: arithmetic of the one-exception case (`s4/ONE-EXCEPTION.md`, `q = 0`)

The structural lemmas of the exceptional case (`Band/Exceptional.lean`, `ExceptionalBounds` with
`k = 3`, so `R = n + 2` and `r = n + 3`) reduce it to integer inequalities in `n`, `b ≥ 3`, `u`,
`v`, `d`, `W` (the trace of `F00` on `E`), `W_t` (the total size of `F00`) and
`T = 3n + 6 - u - v - d`. `fifth_case_absurd` shows they are inconsistent for `n ≥ 13`, the bound
the Vučković–Živković theorem gives (`Counterexample.thirteen_le_ground`). For `8 ≤ n ≤ 12` they
are consistent, so that bound is needed here.

As in the fourth band, the trace weight replaces Vaughan's theorem: `trace_key` gives
`bW + 2(b - κ)(n - d) ≤ 2b(n + 3)`.

* `b = 3`: the averaged bound forces `uv ≥ (n + 2)(n - 3)`, so `6(u + v) > 7(n + 3)`, every
  member of `F00` not inside `E` meets `E` twice, and `trace_key` fails (`fifth_b3`).
* `b = 4`: if `u + v ≤ n + 3`, then `2uv ≥ (n + 2)(n - 4)` exceeds `(n + 3)² / 2`; otherwise the
  block is atomic, `W ≥ n + 2d`, and `trace_key` gives `n + d ≤ 12` (`fifth_b4`).
* `b ≥ 5`, attached: the incidence bound fails (`fifth_attached`).
* `b ≥ 5`, atomic: if `u + v > n + 3`, `trace_key` gives `(b - 2) n ≤ 6b`; otherwise the incidence
  bound forces `d ≥ (b - 5)² + 7(b - 5) + 5`, and `trace_key` with `(d - 1)² ≤ W` fails
  (`fifth_atomic`).
-/

namespace FranklHeightSix

/-- `b = 3`. -/
theorem fifth_b3 {n d u v W Wt : ℕ} (h13 : 13 ≤ n)
    (hW1 : (n + 2) * Wt + u * v * 2 ≤ u * v * 3 + (n + 2) * (n + 2) * 2 + (n + 2) * 3)
    (hW2 : 3 * n + 3 < Wt) (hout : (n + 2) * W + u * v * 2 ≤ (n + 2) * (n + 2) * 2)
    (h2 : 7 * (n + 3) < 6 * (u + v) → 2 * n + d ≤ W) (hd : d ≤ n)
    (htr : W + (n - d) ≤ Wt) : False := by
  have hk := trace_key (R := n + 2) (b := 3) (by omega) (by norm_num) hW1 hout htr
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  have h3 : (m + 15) * (3 * m + 43) ≤ (m + 15) * Wt := Nat.mul_le_mul_left _ (by omega)
  have huv : (m + 15) * (m + 10) ≤ u * v := by nlinarith
  have hS : 7 * (m + 13 + 3) < 6 * (u + v) := by
    by_contra hS
    have := four_mul_le_sq (c := 6) (s := 7 * (m + 16)) huv (by omega)
    nlinarith
  have := h2 hS
  omega

/-- `b = 4`. -/
theorem fifth_b4 {n d u v W Wt : ℕ} (h13 : 13 ≤ n)
    (hW1 : (n + 2) * Wt + u * v * 2 ≤ u * v * 4 + (n + 2) * (n + 2) * 2 + (n + 2) * 4)
    (hW2 : 3 * n + 3 < Wt) (hout : (n + 2) * W + u * v * 2 ≤ (n + 2) * (n + 2) * 2)
    (h1 : n + 3 < u + v → n + 2 * d ≤ W) (hd : d ≤ n)
    (hsplit : (u + v + 4 ≤ n ∧ d ≤ 1) ∨ W + 3 * (n - d) ≤ Wt) : False := by
  rcases Nat.lt_or_ge (n + 3) (u + v) with hS | hS
  · rcases hsplit with ⟨h, -⟩ | htr
    · omega
    · have hk := trace_key (R := n + 2) (b := 4) (by omega) (by norm_num) hW1 hout htr
      have := h1 hS
      omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have h3 : (m + 15) * (3 * m + 43) ≤ (m + 15) * Wt := Nat.mul_le_mul_left _ (by omega)
    have huv : (m + 15) * (m + 9) ≤ 2 * (u * v) := by nlinarith
    have := two_mul_le_sq (c := 1) (s := m + 16) huv (by omega)
    nlinarith

/-- `b ≥ 5`, attached block: the incidence bound fails. -/
theorem fifth_attached {n b d u v T : ℕ} (hb : 5 ≤ b) (hatt : u + v + b ≤ n) (hd1 : d ≤ 1)
    (hT : T + (u + v + d) = 3 * n + 6) (hinc : (b - 2) * T ≤ b * (n + 5)) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
  rw [show c + 5 - 2 = c + 3 by omega] at hinc
  have h : (c + 3) * (2 * n + c + 10) ≤ (c + 3) * T := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- The last step of the all-atomic case, with `b = c + 5`, `d = g + 3` and
`n = g + c + 9 + e`. -/
theorem fifth_atomic_last {c e g W : ℕ}
    (hk : (c + 5) * W + 2 * ((c + 4) * (c + 6 + e)) ≤ 2 * (c + 5) * (g + c + 12 + e))
    (hW : (c + 5) * ((g + 2) * (g + 2)) ≤ (c + 5) * W)
    (hg : c * c + 7 * c + 2 + e * (c + 3) ≤ g) (hn : 4 ≤ g + c + e) : False := by
  nlinarith [Nat.zero_le (c * e), Nat.zero_le (e * e), Nat.zero_le (c * g), Nat.zero_le (g * e),
    Nat.zero_le (c * (e * e)), Nat.zero_le (c * c * g)]

/-- `b ≥ 5`, all-atomic block. -/
theorem fifth_atomic {n b d u v W Wt T : ℕ} (h13 : 13 ≤ n) (hb : 5 ≤ b) (hd : d + b + 1 ≤ n)
    (hW1 : (n + 2) * Wt + u * v * 2 ≤ u * v * b + (n + 2) * (n + 2) * 2 + (n + 2) * b)
    (hout : (n + 2) * W + u * v * 2 ≤ (n + 2) * (n + 2) * 2)
    (h1 : n + 3 < u + v → n + 2 * d ≤ W) (hsq : (d - 1) ^ 2 ≤ W)
    (hT : T + (u + v + d) = 3 * n + 6) (hinc : (b - 1) * T ≤ b * (n + 5))
    (htr : W + (b - 1) * (n - d) ≤ Wt) : False := by
  have hk := trace_key (R := n + 2) (by omega) (by omega) hW1 hout htr
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = d + (c + 5) + 1 + e := ⟨n - (d + (c + 5) + 1), by omega⟩
  rw [show c + 5 - 1 = c + 4 by omega,
    show d + (c + 5) + 1 + e - d = c + 6 + e by omega] at hk
  rw [show c + 5 - 1 = c + 4 by omega] at hinc
  rcases Nat.lt_or_ge (d + (c + 5) + 1 + e + 3) (u + v) with hS | hS
  · have := h1 hS
    nlinarith
  · have hT' : (c + 4) * (d + 2 * c + 15 + 2 * e) ≤ (c + 4) * T :=
      Nat.mul_le_mul_left _ (by omega)
    have hd6 : c * c + 7 * c + 5 + e * (c + 3) ≤ d := by nlinarith
    obtain ⟨g, rfl⟩ : ∃ g, d = g + 3 := ⟨d - 3, by omega⟩
    have hsq' : (g + 2) * (g + 2) ≤ W := by
      rw [show g + 3 - 1 = g + 2 by omega, sq] at hsq
      exact hsq
    exact fifth_atomic_last (hk.trans_eq (by ring)) (Nat.mul_le_mul_left _ hsq') (by omega)
      (by omega)

/-- **The exceptional case of the fifth band is impossible** for `n ≥ 13`: the integer facts
`ExceptionalBounds` with `k = 3` (`R = n + 2`) are inconsistent. -/
theorem fifth_case_absurd {n b d u v W Wt T : ℕ} (h13 : 13 ≤ n) (hb : 3 ≤ b) (hd : d + b + 1 ≤ n)
    (hW1 : (n + 2) * Wt + u * v * 2 ≤ u * v * b + (n + 2) * (n + 2) * 2 + (n + 2) * b)
    (hW2 : 3 * n + 3 < Wt) (hout : (n + 2) * W + u * v * 2 ≤ (n + 2) * (n + 2) * 2)
    (h2 : 7 * (n + 3) < 6 * (u + v) → 2 * n + d ≤ W)
    (h1 : n + 3 < u + v → n + 2 * d ≤ W) (hsq : (d - 1) ^ 2 ≤ W)
    (hT : T + (u + v + d) = 3 * n + 6) (hinc : (b - 2) * T ≤ b * (n + 5))
    (htr : W + (b - 2) * (n - d) ≤ Wt)
    (hsplit : (u + v + b ≤ n ∧ d ≤ 1) ∨
      ((b - 1) * T ≤ b * (n + 5) ∧ W + (b - 1) * (n - d) ≤ Wt)) : False := by
  rcases Nat.lt_or_ge b 5 with hb5 | hb5
  · rcases Nat.lt_or_ge b 4 with hb4 | hb4
    · obtain rfl : b = 3 := by omega
      exact fifth_b3 h13 hW1 hW2 hout h2 (by omega) (by simpa using htr)
    · obtain rfl : b = 4 := by omega
      exact fifth_b4 h13 hW1 hW2 hout h1 (by omega)
        (hsplit.imp_right fun h => by simpa using h.2)
  · rcases hsplit with ⟨hatt, hd1⟩ | ⟨hinc1, htr1⟩
    · exact fifth_attached hb5 hatt hd1 hT hinc
    · exact fifth_atomic h13 hb5 hd hW1 hout h1 hsq hT hinc1 htr1

end FranklHeightSix
