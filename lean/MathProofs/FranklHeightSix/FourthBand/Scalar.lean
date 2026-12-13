import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fourth band: arithmetic of the exceptional case (`EXCLUDE-S3.md`)

The structural lemmas of the exceptional case (`Band/Exceptional.lean`, `ExceptionalBounds` with
`k = 2`, so `R = n + 1` and `r = n + 2`) reduce it to integer inequalities in `n`, `b ≥ 3`, `u`,
`v`, `d`, `W` (the trace of `F00` on `E`), `W_t` (the total size of `F00`) and
`T = 3n + 4 - u - v - d`. `fourth_case_absurd` shows they are inconsistent for `n ≥ 8`.

The proof departs from `EXCLUDE-S3.md`. That argument bounds the excess `W_t - 3n` below by
Vaughan's three-sets theorem and needs `n ≥ 13` from the Vučković–Živković theorem. Here the trace
weight `W_t ≥ W + (b - κ)(n - d)` (each member of `F00` not inside `E` meets `B` in at least
`b - κ` points) does that work: eliminating `uv` from the two averaged bounds gives
`bW + 2(b - κ)(n - d) ≤ 2b(n + 2)` (`trace_key`).

* `b = 3`: the averaged bound forces `uv ≥ n² - 1`, so `6(u + v) > 7(n + 2)`, every member of
  `F00` not inside `E` meets `E` twice, and `trace_key` fails (`fourth_b3`).
* `b = 4`: attached, `u + v ≤ n - 4` contradicts `2uv ≥ (n + 1)(n - 2)`; atomic, `u + v > n + 2`,
  and `trace_key` leaves only `n = 8`, `d = 0`, where the incidence bound gives `u + v ≥ 12`
  (`fourth_b4`).
* `b ≥ 5`, attached: the incidence bound fails (`fourth_attached`).
* `b ≥ 5`, atomic: if `u + v > n + 2`, `trace_key` gives `(b - 2) n ≤ 4b`; otherwise the
  incidence bound forces `d ≥ 6` and `trace_key` with `(d - 1)² ≤ W` fails (`fourth_atomic`).
-/

namespace FranklHeightSix

/-- Eliminating `P = uv` from the two averaged bounds: with the trace weight `W + c ≤ W_t`,
`R W_t + 2P ≤ bP + 2R² + Rb` and `R W + 2P ≤ 2R²` give `bW + 2c ≤ 2b(R + 1)`. -/
theorem trace_key {R b W Wt P c : ℕ} (hR : 0 < R) (hb : 2 ≤ b)
    (hW1 : R * Wt + P * 2 ≤ P * b + R * R * 2 + R * b) (hout : R * W + P * 2 ≤ R * R * 2)
    (htr : W + c ≤ Wt) : b * W + 2 * c ≤ 2 * b * (R + 1) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
  have h1 : R * (W + c) ≤ R * Wt := Nat.mul_le_mul_left R htr
  have h2 : b' * (R * W + P * 2) ≤ b' * (R * R * 2) := Nat.mul_le_mul_left b' hout
  refine Nat.le_of_mul_le_mul_left (c := R) ?_ hR
  nlinarith

/-- `uv ≥ m` with `c (u + v) ≤ s` forces `4c²m ≤ s²`. -/
theorem four_mul_le_sq {u v m c s : ℕ} (hm : m ≤ u * v) (hs : c * (u + v) ≤ s) :
    4 * (c * c * m) ≤ s * s := by
  have h1 : c * (u + v) * (c * (u + v)) ≤ s * s := Nat.mul_le_mul hs hs
  have h2 : 4 * (u * v) ≤ (u + v) * (u + v) := by nlinarith [sq_nonneg ((u : ℤ) - v)]
  have h3 : c * c * (4 * m) ≤ c * c * ((u + v) * (u + v)) :=
    Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left 4 hm) h2)
  nlinarith

/-- The fourth band with `b = 3`: `uv ≥ n² - 1` forces `6(u + v) > 7(n + 2)`. -/
theorem fourth_b3 {n d u v W Wt : ℕ} (h8 : 8 ≤ n)
    (hW1 : (n + 1) * Wt + u * v * 2 ≤ u * v * 3 + (n + 1) * (n + 1) * 2 + (n + 1) * 3)
    (hW2 : 3 * n + 3 < Wt) (hout : (n + 1) * W + u * v * 2 ≤ (n + 1) * (n + 1) * 2)
    (h2 : 7 * (n + 2) < 6 * (u + v) → 2 * n + d ≤ W) (hd : d + 4 ≤ n)
    (htr : W + (n - d) ≤ Wt) : False := by
  have hk := trace_key (by omega) (le_refl _ |>.trans (by norm_num : 2 ≤ 3)) hW1 hout htr
  have hP : (n + 1) * (n - 1) ≤ u * v := by
    have := Nat.mul_le_mul_left (n + 1) (show 3 * n + 4 ≤ Wt by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  have hS : 7 * (n + 2) < 6 * (u + v) := by
    by_contra hS
    have := four_mul_le_sq hP (c := 6) (s := 7 * (n + 2)) (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at this
    nlinarith
  have := h2 hS
  omega

/-- `2uv ≥ m` with `c (u + v) ≤ s` forces `2c²m ≤ s²`. -/
theorem two_mul_le_sq {u v m c s : ℕ} (hm : m ≤ 2 * (u * v)) (hs : c * (u + v) ≤ s) :
    2 * (c * c * m) ≤ s * s := by
  have h1 : c * (u + v) * (c * (u + v)) ≤ s * s := Nat.mul_le_mul hs hs
  have h2 : 4 * (u * v) ≤ (u + v) * (u + v) := by nlinarith [sq_nonneg ((u : ℤ) - v)]
  have h3 : c * c * (2 * m) ≤ c * c * ((u + v) * (u + v)) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- The fourth band with `b = 4`. Attached: `u + v ≤ n - 4` contradicts `2uv ≥ (n + 1)(n - 2)`.
Atomic: `u + v > n + 2`, so `W ≥ n + 2d`, which the trace bound allows only at `n = 8`, `d = 0`;
there the incidence bound gives `u + v ≥ 12`, so `W ≥ 16`. -/
theorem fourth_b4 {n d u v W Wt T : ℕ} (h8 : 8 ≤ n)
    (hW1 : (n + 1) * Wt + u * v * 2 ≤ u * v * 4 + (n + 1) * (n + 1) * 2 + (n + 1) * 4)
    (hW2 : 3 * n + 3 < Wt) (hout : (n + 1) * W + u * v * 2 ≤ (n + 1) * (n + 1) * 2)
    (h2 : 7 * (n + 2) < 6 * (u + v) → 2 * n + d ≤ W)
    (h1 : n + 2 < u + v → n + 2 * d ≤ W) (hd : d + 5 ≤ n)
    (hT : T + (u + v + d) = 3 * n + 4)
    (hsplit : (u + v + 4 ≤ n ∧ d ≤ 1) ∨ (3 * T ≤ 4 * (n + 4) ∧ W + 3 * (n - d) ≤ Wt)) :
    False := by
  have hP : (n + 1) * (n - 2) ≤ 2 * (u * v) := by
    have := Nat.mul_le_mul_left (n + 1) (show 3 * n + 4 ≤ Wt by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  rcases hsplit with ⟨hatt, -⟩ | ⟨hinc, htr⟩
  · have := two_mul_le_sq hP (c := 1) (s := n - 4) (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simp only [show m + 8 - 4 = m + 4 by omega, show m + 8 - 2 = m + 6 by omega] at this
    nlinarith
  · have hS : n + 2 < u + v := by
      by_contra hS
      have := two_mul_le_sq hP (c := 1) (s := n + 2) (by omega)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      simp only [show m + 8 - 2 = m + 6 by omega] at this
      nlinarith
    have hW := h1 hS
    have hk := trace_key (by omega) (by norm_num : 2 ≤ 4) hW1 hout htr
    have hn : n = 8 ∧ d = 0 := by omega
    obtain ⟨rfl, rfl⟩ := hn
    have := h2 (by omega)
    omega

/-- The fourth band, attached block with `b ≥ 5`: the incidence bound
`(b - 2) T ≤ b (n + 4)` fails once `u + v + d ≤ n - b + 1`. -/
theorem fourth_attached {n b d u v T : ℕ} (hb : 5 ≤ b) (hatt : u + v + b ≤ n) (hd1 : d ≤ 1)
    (hT : T + (u + v + d) = 3 * n + 4) (hinc : (b - 2) * T ≤ b * (n + 4)) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
  have hT' : 2 * n + 8 + c ≤ T := by omega
  have := Nat.mul_le_mul_left (c + 3) hT'
  rw [show c + 5 - 2 = c + 3 by omega] at hinc
  nlinarith

/-- The last step of the atomic block: with `d = g + 3`, `b = c + 5` and `n = d + b + 1 + e`, the
trace bound `b (d - 1)² + 2(b - 1)(n - d) ≤ 2b(n + 2)` fails once `g ≥ 3 + 3e`. -/
theorem atomic_last {c e g W : ℕ}
    (hk : (c + 5) * W + 2 * ((c + 4) * (c + 6 + e)) ≤ 2 * (c + 5) * (g + c + 11 + e))
    (hW : (c + 5) * ((g + 2) * (g + 2)) ≤ (c + 5) * W) (hg : 3 + 3 * e ≤ g) : False := by
  have h1 : (c + 5) * ((3 + 3 * e) * (3 + 3 * e)) ≤ (c + 5) * (g * g) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hg hg)
  nlinarith [Nat.zero_le (c * e), Nat.zero_le (e * e), Nat.zero_le (c * (e * e)),
    Nat.zero_le (c * g), Nat.zero_le g]

/-- The fourth band, atomic block with `b ≥ 5`. If `u + v > n + 2`, then `W ≥ n + 2d` and the
trace bound gives `(b - 2) n ≤ 4b`. Otherwise the incidence bound gives
`d ≥ 6 + c² + 7c + e(c + 3)` (`b = c + 5`, `n = d + b + 1 + e`), against `(d - 1)² ≤ W`. -/
theorem fourth_atomic {n b d u v W Wt T : ℕ} (h8 : 8 ≤ n) (hb : 5 ≤ b) (hd : d + b + 1 ≤ n)
    (hW1 : (n + 1) * Wt + u * v * 2 ≤ u * v * b + (n + 1) * (n + 1) * 2 + (n + 1) * b)
    (hout : (n + 1) * W + u * v * 2 ≤ (n + 1) * (n + 1) * 2)
    (h1 : n + 2 < u + v → n + 2 * d ≤ W) (hsq : (d - 1) ^ 2 ≤ W)
    (hT : T + (u + v + d) = 3 * n + 4) (hinc : (b - 1) * T ≤ b * (n + 4))
    (htr : W + (b - 1) * (n - d) ≤ Wt) : False := by
  have hk := trace_key (by omega) (by omega : 2 ≤ b) hW1 hout htr
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = d + (c + 5) + 1 + e := ⟨n - (d + (c + 5) + 1), by omega⟩
  rw [show d + (c + 5) + 1 + e - d = c + 6 + e by omega, show c + 5 - 1 = c + 4 by omega] at hk
  rw [show c + 5 - 1 = c + 4 by omega] at hinc
  rcases Nat.lt_or_ge (d + (c + 5) + 1 + e + 2) (u + v) with hS | hS
  · have := h1 hS
    nlinarith
  · have hT' : d + 2 * c + 14 + 2 * e ≤ T := by omega
    have hI1 := Nat.mul_le_mul_left (c + 4) hT'
    have hd6 : c * c + 7 * c + 6 + e * (c + 3) ≤ d := by nlinarith
    have h3e : e * 3 ≤ e * (c + 3) := Nat.mul_le_mul_left e (by omega)
    have hg : 3 + 3 * e ≤ d - 3 := by omega
    obtain ⟨g, rfl⟩ : ∃ g, d = g + 3 := ⟨d - 3, by omega⟩
    rw [show g + 3 - 1 = g + 2 by omega, sq] at hsq
    rw [Nat.add_sub_cancel] at hg
    exact atomic_last (W := W) (hk.trans_eq (by ring)) (Nat.mul_le_mul_left _ hsq) hg

/-- **Arithmetic of the fourth band's exceptional case** (`EXCLUDE-S3.md`, realized block), in the
variables of `hard_case_absurd` with `R = n + 1`, `r = n + 2`, and the trace weight `htr`. -/
theorem fourth_case_absurd {n b d u v W Wt T : ℕ} (h8 : 8 ≤ n) (hb : 3 ≤ b) (hd : d + b + 1 ≤ n)
    (hW1 : (n + 1) * Wt + u * v * 2 ≤ u * v * b + (n + 1) * (n + 1) * 2 + (n + 1) * b)
    (hW2 : 3 * n + 3 < Wt) (hout : (n + 1) * W + u * v * 2 ≤ (n + 1) * (n + 1) * 2)
    (h2 : 7 * (n + 2) < 6 * (u + v) → 2 * n + d ≤ W)
    (h1 : n + 2 < u + v → n + 2 * d ≤ W) (hsq : (d - 1) ^ 2 ≤ W)
    (hT : T + (u + v + d) = 3 * n + 4) (hinc : (b - 2) * T ≤ b * (n + 4))
    (htr : W + (b - 2) * (n - d) ≤ Wt)
    (hsplit : (u + v + b ≤ n ∧ d ≤ 1) ∨
      ((b - 1) * T ≤ b * (n + 4) ∧ W + (b - 1) * (n - d) ≤ Wt)) : False := by
  rcases Nat.lt_or_ge b 5 with hb4 | hb5
  · rcases Nat.lt_or_ge b 4 with hb3 | hb4'
    · obtain rfl : b = 3 := by omega
      exact fourth_b3 h8 hW1 hW2 hout h2 (by omega) (by simpa using htr)
    · obtain rfl : b = 4 := by omega
      exact fourth_b4 h8 hW1 hW2 hout h2 h1 (by omega) hT (by simpa using hsplit)
  · rcases hsplit with ⟨hatt, hd1⟩ | ⟨hinc1, htr1⟩
    · exact fourth_attached hb5 hatt hd1 hT hinc
    · exact fourth_atomic h8 hb5 hd hW1 hout h1 hsq hT hinc1 htr1

end FranklHeightSix
