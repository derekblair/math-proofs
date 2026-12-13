import MathProofs.FranklHeightSix.FourthBand.Scalar

/-!
# The sixth band: arithmetic of the one-exception case (`s5/S5-ONE-EXCEPTION.md`, `q = 0`)

The structural lemmas of the exceptional case (`Band/Exceptional.lean`, `ExceptionalBounds` with
`k = 4`, so `R = n + 3` and `r = n + 4`) reduce it to integer inequalities in `n`, `b ≥ 3`, `u`,
`v`, `d`, `W` (the trace of `F00` on `E`), `W_t` (the total size of `F00`) and
`T = 3n + 8 - u - v - d`. Unlike the fifth band, the low weight `W_t ≥ 3n + 4` is too weak here:
the facts are consistent at `n = 13`. `sixth_case_absurd` adds Vaughan's weight bound
`W_t ≥ 4n - 2` (`IsMinimum.cell00_triple_weight`, from Vaughan's three-sets theorem) and shows
they are then inconsistent for `n ≥ 13`.

* `b ≤ 4`: the averaged bound and `W_t ≥ 4n - 2` force `uv ≥ (n + 3)(n - 6)`, so
  `6(u + v) > 7(n + 4)`, every member of `F00` not inside `E` meets `E` twice, and the bound on the
  trace inside `E` fails (`sixth_small_b`).
* `b ≥ 5`, attached: the incidence bound fails (`sixth_attached`).
* `b ≥ 5`, atomic: `trace_key` gives `bW + 2(b - 1)(n - d) ≤ 2b(n + 4)`. If `6(u + v) > 7(n + 4)`
  this fails outright; if `n + 4 < u + v` it leaves only `b = 5`, `n = 13`, `d = 0`, where the
  incidence bound fails; otherwise the incidence bound forces `d ≥ c² + 7c + 4 + e(c + 3)`
  (`b = c + 5`, `n = d + b + 1 + e`), against `(d - 1)² ≤ W` (`sixth_atomic`).
-/

namespace FranklHeightSix

/-- `b ≤ 4`: `uv ≥ (n + 3)(n - 6)` forces `6(u + v) > 7(n + 4)`, so `W ≥ 2n`, against the trace
bound inside `E`. -/
theorem sixth_small_b {n b d u v W Wt : ℕ} (h13 : 13 ≤ n) (hb3 : 3 ≤ b) (hb4 : b ≤ 4)
    (hW1 : (n + 3) * Wt + u * v * 2 ≤ u * v * b + (n + 3) * (n + 3) * 2 + (n + 3) * b)
    (hV : 4 * n ≤ Wt + 2) (hout : (n + 3) * W + u * v * 2 ≤ (n + 3) * (n + 3) * 2)
    (h2 : 7 * (n + 4) < 6 * (u + v) → 2 * n + d ≤ W) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  have hV' := Nat.mul_le_mul_left (m + 16) hV
  have hP : (m + 16) * (m + 7) ≤ u * v := by
    rcases (show b = 3 ∨ b = 4 by omega) with rfl | rfl <;> nlinarith
  have hS : 7 * (m + 13 + 4) < 6 * (u + v) := by
    by_contra hS
    have := four_mul_le_sq hP (c := 6) (s := 7 * (m + 13 + 4)) (by omega)
    nlinarith
  have hW := Nat.mul_le_mul_left (m + 16) (show 2 * (m + 13) ≤ W by have := h2 hS; omega)
  nlinarith

/-- `b ≥ 5`, attached block: the incidence bound `(b - 2) T ≤ b (n + 6)` fails once
`u + v + d ≤ n - b + 1`. -/
theorem sixth_attached {n b d u v T : ℕ} (hb : 5 ≤ b) (hatt : u + v + b ≤ n) (hd1 : d ≤ 1)
    (hT : T + (u + v + d) = 3 * n + 8) (hinc : (b - 2) * T ≤ b * (n + 6)) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
  have hT' : 2 * n + 12 + c ≤ T := by omega
  have := Nat.mul_le_mul_left (c + 3) hT'
  rw [show c + 5 - 2 = c + 3 by omega] at hinc
  nlinarith

/-- The last step of the atomic block: with `d = g + 3`, `b = c + 5` and `n = d + b + 1 + e`, the
trace bound `b (d - 1)² + 2(b - 1)(n - d) ≤ 2b(n + 4)` fails once `g ≥ 4` and
`g ≥ 1 + 3e + 7c`. -/
theorem sixth_atomic_last {c e g W : ℕ}
    (hk : (c + 5) * W + 2 * ((c + 4) * (c + 6 + e)) ≤ 2 * (c + 5) * (g + c + 13 + e))
    (hW : (c + 5) * ((g + 2) * (g + 2)) ≤ (c + 5) * W) (hg4 : 4 ≤ g)
    (hg : 1 + 3 * e + 7 * c ≤ g) : False := by
  have h1 : (c + 5) * (4 * g) ≤ (c + 5) * (g * g) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right g hg4)
  have h2 : (c + 5) * (1 + 3 * e + 7 * c) ≤ (c + 5) * g := Nat.mul_le_mul_left _ hg
  have h3 : (c + 5) * 4 ≤ (c + 5) * g := Nat.mul_le_mul_left _ hg4
  nlinarith [Nat.zero_le (c * e), Nat.zero_le (c * c)]

/-- `b ≥ 5`, all-atomic block. -/
theorem sixth_atomic {n b d u v W Wt T : ℕ} (h13 : 13 ≤ n) (hb : 5 ≤ b) (hd : d + b + 1 ≤ n)
    (hW1 : (n + 3) * Wt + u * v * 2 ≤ u * v * b + (n + 3) * (n + 3) * 2 + (n + 3) * b)
    (hout : (n + 3) * W + u * v * 2 ≤ (n + 3) * (n + 3) * 2)
    (h2 : 7 * (n + 4) < 6 * (u + v) → 2 * n + d ≤ W)
    (h1 : n + 4 < u + v → n + 2 * d ≤ W) (hsq : (d - 1) ^ 2 ≤ W)
    (hT : T + (u + v + d) = 3 * n + 8) (hinc : (b - 1) * T ≤ b * (n + 6))
    (htr : W + (b - 1) * (n - d) ≤ Wt) : False := by
  have hk := trace_key (R := n + 3) (by omega) (by omega : 2 ≤ b) hW1 hout htr
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = d + (c + 5) + 1 + e := ⟨n - (d + (c + 5) + 1), by omega⟩
  rw [show d + (c + 5) + 1 + e - d = c + 6 + e by omega, show c + 5 - 1 = c + 4 by omega] at hk
  rw [show c + 5 - 1 = c + 4 by omega] at hinc
  rcases Nat.lt_or_ge (7 * (d + (c + 5) + 1 + e + 4)) (6 * (u + v)) with hS2 | hS2
  · have := Nat.mul_le_mul_left (c + 5) (h2 hS2)
    nlinarith
  rcases Nat.lt_or_ge (d + (c + 5) + 1 + e + 4) (u + v) with hS | hS
  · have hW' := Nat.mul_le_mul_left (c + 5) (h1 hS)
    have hkey : (c + 5) * d + c * c + c + c * e + 3 * e ≤ 22 := by nlinarith
    have hc : c = 0 := by
      by_contra hc0
      have h1c : 1 ≤ c := Nat.one_le_iff_ne_zero.2 hc0
      nlinarith [sq_nonneg ((c : ℤ) - 2), Nat.mul_le_mul_right d h1c, Nat.mul_le_mul_right e h1c]
    subst hc
    norm_num at hkey h13 hS2 hT hinc
    omega
  · have hT' : d + 2 * c + 16 + 2 * e ≤ T := by omega
    have hI1 := Nat.mul_le_mul_left (c + 4) hT'
    have hd4 : c * c + 7 * c + 4 + e * (c + 3) ≤ d := by nlinarith
    have h3e : e * 3 ≤ e * (c + 3) := Nat.mul_le_mul_left e (by omega)
    obtain ⟨g, rfl⟩ : ∃ g, d = g + 3 := ⟨d - 3, by omega⟩
    rw [show g + 3 - 1 = g + 2 by omega, sq] at hsq
    have hc7 : 7 * c ≤ c * c + 7 * c := by omega
    exact sixth_atomic_last (W := W) (hk.trans_eq (by ring)) (Nat.mul_le_mul_left _ hsq)
      (by omega) (by omega)

/-- **The exceptional case of the sixth band is impossible** for `n ≥ 13` given Vaughan's weight
bound `W_t ≥ 4n - 2`: with it, the integer facts `ExceptionalBounds` with `k = 4` (`R = n + 3`) are
inconsistent. -/
theorem sixth_case_absurd {n b d u v W Wt T : ℕ} (h13 : 13 ≤ n) (hb : 3 ≤ b) (hd : d + b + 1 ≤ n)
    (hW1 : (n + 3) * Wt + u * v * 2 ≤ u * v * b + (n + 3) * (n + 3) * 2 + (n + 3) * b)
    (hV : 4 * n ≤ Wt + 2) (hout : (n + 3) * W + u * v * 2 ≤ (n + 3) * (n + 3) * 2)
    (h2 : 7 * (n + 4) < 6 * (u + v) → 2 * n + d ≤ W)
    (h1 : n + 4 < u + v → n + 2 * d ≤ W) (hsq : (d - 1) ^ 2 ≤ W)
    (hT : T + (u + v + d) = 3 * n + 8) (hinc : (b - 2) * T ≤ b * (n + 6))
    (hsplit : (u + v + b ≤ n ∧ d ≤ 1) ∨
      ((b - 1) * T ≤ b * (n + 6) ∧ W + (b - 1) * (n - d) ≤ Wt)) : False := by
  rcases Nat.lt_or_ge b 5 with hb5 | hb5
  · exact sixth_small_b h13 hb (by omega) hW1 hV hout h2
  · rcases hsplit with ⟨hatt, hd1⟩ | ⟨hinc1, htr1⟩
    · exact sixth_attached hb5 hatt hd1 hT hinc
    · exact sixth_atomic h13 hb5 hd hW1 hout h2 h1 hsq hT hinc1 htr1

end FranklHeightSix
