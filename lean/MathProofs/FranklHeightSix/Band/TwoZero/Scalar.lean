import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The case `(p, q) = (2, 0)` with one large cross union: arithmetic

In the case `(p, q) = (2, 0)` of the band `|F| = 4n + 2k` (`k = 3, 4`), `N11 = N00 = n + 1` and
`N10 = N01 = n + k - 1`. When one member `E` of `F11` is the only union of a member of `F10` and a
member of `F01` leaving more than two points uncovered, the structural lemmas (`Band/TwoZero.lean`)
reduce the case to the integer facts `TwoZeroBounds`, with `R = n + k - 2` the trimmed fibre size:

* `b ≥ 3`, the points outside `E`; `d`, the members of `F00` inside `E`; `u`, `v`, the members
  of the trimmed `F10`, `F01` inside `E`; `W`, `W_B`, the traces of `F00` on `E` and outside it;
* **averaging with the local caps**, over `T00 = ⋃ F00` and over `E`:
  `R(W + W_B) + 2uv ≤ b uv + 2R² + W + 2W_B` and `RW + 2uv ≤ 2R² + W`;
* **the low weight** `W + W_B ≥ 3(n + 1) + 4`, and `W ≥ 3d`;
* **the quota**: if `u + v > R + 1`, each member of `F00` not inside `E` meets `E`, so
  `W ≥ n + 1 + 2d`;
* **traces**: an atomic block has `W_B ≥ (b - 1)(n + 1 - d)`; otherwise
  `W_B ≥ (b - 2)(n + 1 - d)`, `u + v + b ≤ n` and `d ≤ 1`.

`two_zero_small_absurd` is the case with no large cross union: there the averaging gives
`R W_t ≤ 2R² + 2W_t`, against the low weight `W_t ≥ 3(n + 1) + 4`.

`two_zero_case_absurd` shows that the facts `TwoZeroBounds` are inconsistent for `n ≥ 13` and
`R = n + 1, n + 2`, for every `b`:

* with the quota (`two_zero_quota`; the block is then atomic): twice the first bound and `b - 2`
  times the second eliminate `uv`, `b(R - 1)W + 2(R - 2)W_B ≤ 2bR²`, which the low weight
  contradicts for `b = 3` and the trace for `b ≥ 4`;
* without it, `4uv ≤ (R + 1)²`: for `b ≤ 4` the first bound contradicts the low weight
  (`two_zero_small_b`); for `b ≥ 5` an atomic block contradicts a combination of both bounds,
  the trace, `W ≥ 3d` and `4uv ≤ (R + 1)²` (`two_zero_atomic`), and otherwise `4uv ≤ (n - 5)²`
  and the trace contradict the first bound (`two_zero_attached`).
-/

namespace FranklHeightSix

/-- **No large cross union.** `R W_t ≤ 2R² + 2W_t` and the low weight `W_t ≥ 3(n + 1) + 4` are
inconsistent for `n ≥ 6` and `R = n + 1, n + 2`. -/
theorem two_zero_small_absurd {n R W : ℕ} (h6 : 6 ≤ n) (hR : R = n + 1 ∨ R = n + 2)
    (h : R * W ≤ R * R * 2 + 2 * W) (hlow : 3 * (n + 1) + 3 < W) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have hW : 3 * m + 25 ≤ W := by omega
  rcases hR with rfl | rfl
  · have := Nat.mul_le_mul_left (m + 5) hW
    nlinarith
  · have := Nat.mul_le_mul_left (m + 6) hW
    nlinarith

/-- The integer facts of the case `(2, 0)` with one large cross union `E` (`TwoZero.bounds`): `n`
is the universe size, `R = n + k - 2` the trimmed fibre size, `b = |U \ E|`, `d` the number of
members of `F00` inside `E`, `u`, `v` the members of the trimmed `F10`, `F01` inside `E`, and `W`,
`Wb` the traces of `F00` on `E` and outside `E`. -/
structure TwoZeroBounds (n R b d u v W Wb : ℕ) : Prop where
  three_le : 3 ≤ b
  d_le : d ≤ n + 1
  total : R * (W + Wb) + u * v * 2 ≤ u * v * b + R * R * 2 + (W + 2 * Wb)
  inside : R * W + u * v * 2 ≤ R * R * 2 + W
  low : 3 * (n + 1) + 3 < W + Wb
  three_d : 3 * d ≤ W
  quota : R + 1 < u + v → n + 1 + 2 * d ≤ W
  split : (b - 1) * (n + 1 - d) ≤ Wb ∨ ((b - 2) * (n + 1 - d) ≤ Wb ∧ u + v + b ≤ n ∧ d ≤ 1)

/-- **With the quota.** Twice the first bound and `b - 2` times the second eliminate `uv`:
`b(R - 1)W + 2(R - 2)W_B ≤ 2bR²`. With `W ≥ n + 1 + 2d`, the low weight contradicts it for
`b = 3`, and the trace `W_B ≥ (b - 1)(n + 1 - d)` for `b ≥ 4`. -/
theorem two_zero_quota {n R b d e u v W Wb : ℕ} (h13 : 13 ≤ n) (hR : R = n + 1 ∨ R = n + 2)
    (hb : 3 ≤ b) (he : d + e = n + 1)
    (htot : R * (W + Wb) + u * v * 2 ≤ u * v * b + R * R * 2 + (W + 2 * Wb))
    (hin : R * W + u * v * 2 ≤ R * R * 2 + W) (hlow : 3 * (n + 1) + 3 < W + Wb)
    (hW : n + 1 + 2 * d ≤ W) (htr : (b - 1) * e ≤ Wb) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 3 := ⟨b - 3, by omega⟩
  rw [show c + 3 - 1 = c + 2 by omega] at htr
  have h1 := Nat.mul_le_mul_left (c + 1) hin
  have hE : (c + 3) * R * W + 2 * R * Wb ≤ 2 * (c + 3) * R * R + (c + 3) * W + 4 * Wb := by
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, 13 + m = n := ⟨n - 13, by omega⟩
  have hlow' : 3 * m + 46 ≤ W + Wb := by omega
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rcases hR with rfl | rfl
    · have h2 := Nat.mul_le_mul_left (2 * (m + 12)) hlow'
      have h3 := Nat.mul_le_mul_left (m + 15) hW
      nlinarith
    · have h2 := Nat.mul_le_mul_left (2 * (m + 13)) hlow'
      have h3 := Nat.mul_le_mul_left (m + 16) hW
      nlinarith
  · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rcases hR with rfl | rfl
    · have h2 := Nat.mul_le_mul_left ((c + 4) * (m + 13)) hW
      have h3 := Nat.mul_le_mul_left (2 * (m + 12)) htr
      have h4 : 2 * (m + 12) * (c + 3) * (d + e) = 2 * (m + 12) * (c + 3) * (m + 14) := by
        rw [he]; ring
      nlinarith [Nat.zero_le (m * c), Nat.zero_le (m * d), Nat.zero_le (c * d)]
    · have h2 := Nat.mul_le_mul_left ((c + 4) * (m + 14)) hW
      have h3 := Nat.mul_le_mul_left (2 * (m + 13)) htr
      have h4 : 2 * (m + 13) * (c + 3) * (d + e) = 2 * (m + 13) * (c + 3) * (m + 14) := by
        rw [he]; ring
      nlinarith [Nat.zero_le (m * c), Nat.zero_le (m * d), Nat.zero_le (c * d)]

/-- **Without the quota, `b ≤ 4`.** With `4uv ≤ (R + 1)²`, the first bound gives
`2(R - 2)(W + W_B) ≤ (R + 1)² + 4R²`, against the low weight. -/
theorem two_zero_small_b {n R b u v W Wb : ℕ} (h13 : 13 ≤ n) (hR : R = n + 1 ∨ R = n + 2)
    (hb : b ≤ 4) (htot : R * (W + Wb) + u * v * 2 ≤ u * v * b + R * R * 2 + (W + 2 * Wb))
    (hlow : 3 * (n + 1) + 3 < W + Wb) (hS : 4 * (u * v) ≤ (R + 1) * (R + 1)) : False := by
  have h1 : u * v * b ≤ u * v * 4 := Nat.mul_le_mul_left _ hb
  obtain ⟨m, rfl⟩ : ∃ m, 13 + m = n := ⟨n - 13, by omega⟩
  have hlow' : 3 * m + 46 ≤ W + Wb := by omega
  rcases hR with rfl | rfl
  · have h2 := Nat.mul_le_mul_left (2 * (m + 12)) hlow'
    nlinarith
  · have h2 := Nat.mul_le_mul_left (2 * (m + 13)) hlow'
    nlinarith

/-- **Without the quota, an atomic block with `b ≥ 5`.** The combination
`12(R - 1)` (first bound) `+ 4((R - 2)(b - 1) - 3(R - 1))` (second bound)
`+ 12(R - 1)(R - 2)` (trace) `+ 4(R - 1)(R - 2)(b - 1)` (`W ≥ 3d`)
`+ (3(R - 1)b - 2(R - 2)(b - 1))` (`4uv ≤ (R + 1)²`) eliminates `W`, `W_B`, `d` and `uv`, and
leaves a negative constant for `n ≥ 13`. -/
theorem two_zero_atomic {n R b d e u v W Wb : ℕ} (h13 : 13 ≤ n) (hR : R = n + 1 ∨ R = n + 2)
    (hb : 5 ≤ b) (he : d + e = n + 1)
    (htot : R * (W + Wb) + u * v * 2 ≤ u * v * b + R * R * 2 + (W + 2 * Wb))
    (hin : R * W + u * v * 2 ≤ R * R * 2 + W) (h3d : 3 * d ≤ W) (htr : (b - 1) * e ≤ Wb)
    (hS : 4 * (u * v) ≤ (R + 1) * (R + 1)) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
  rw [show c + 5 - 1 = c + 4 by omega] at htr
  obtain ⟨m, rfl⟩ : ∃ m, 13 + m = n := ⟨n - 13, by omega⟩
  rcases hR with rfl | rfl
  · have h1 := Nat.mul_le_mul_left (12 * (m + 13)) htot
    have h2 := Nat.mul_le_mul_left (12 * (m + 13) * (m + 12)) htr
    have h3 := Nat.mul_le_mul_left (4 * (m + 13) * (m + 12) * (c + 4)) h3d
    have h4 := Nat.mul_le_mul_left (4 * (m * c + m + 12 * c + 9)) hin
    have h5 := Nat.mul_le_mul_left (m * c + 7 * m + 15 * c + 99) hS
    have h6 : 12 * (m + 13) * (m + 12) * (c + 4) * (d + e) =
        12 * (m + 13) * (m + 12) * (c + 4) * (m + 14) := by
      rw [he]; ring
    nlinarith [Nat.zero_le (m * c), Nat.zero_le (m * m), Nat.zero_le (m * m * c),
      Nat.zero_le (m * m * m), Nat.zero_le (m * m * m * c)]
  · have h1 := Nat.mul_le_mul_left (12 * (m + 14)) htot
    have h2 := Nat.mul_le_mul_left (12 * (m + 14) * (m + 13)) htr
    have h3 := Nat.mul_le_mul_left (4 * (m + 14) * (m + 13) * (c + 4)) h3d
    have h4 := Nat.mul_le_mul_left (4 * (m * c + m + 13 * c + 10)) hin
    have h5 := Nat.mul_le_mul_left (m * c + 7 * m + 16 * c + 106) hS
    have h6 : 12 * (m + 14) * (m + 13) * (c + 4) * (d + e) =
        12 * (m + 14) * (m + 13) * (c + 4) * (m + 14) := by
      rw [he]; ring
    nlinarith [Nat.zero_le (m * c), Nat.zero_le (m * m), Nat.zero_le (m * m * c),
      Nat.zero_le (m * m * m), Nat.zero_le (m * m * m * c)]

/-- **Without the quota, a block that is not atomic, `b ≥ 5`.** With `d ≤ 1` the trace gives
`W_B ≥ (b - 2)n`, and `u + v ≤ n - b` gives `4uv ≤ (n - 5)²`; so the first bound gives
`(b - 2)(4(R - 2)n - (n - 5)²) ≤ 8R²`, false for `n ≥ 13`. -/
theorem two_zero_attached {n R b d e u v W Wb : ℕ} (h13 : 13 ≤ n) (hR : R = n + 1 ∨ R = n + 2)
    (hb : 5 ≤ b) (he : d + e = n + 1)
    (htot : R * (W + Wb) + u * v * 2 ≤ u * v * b + R * R * 2 + (W + 2 * Wb))
    (htr : (b - 2) * e ≤ Wb) (hd : d ≤ 1) (hs : u + v + b ≤ n)
    (hS : 4 * (u * v) ≤ (u + v) * (u + v)) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
  rw [show c + 5 - 2 = c + 3 by omega] at htr
  obtain ⟨m, rfl⟩ : ∃ m, 13 + m = n := ⟨n - 13, by omega⟩
  have hs8 : u + v ≤ m + 8 := by omega
  have hS' : 4 * (u * v) ≤ (m + 8) * (m + 8) := hS.trans (Nat.mul_le_mul hs8 hs8)
  have he' : m + 13 ≤ e := by omega
  have htr' : (c + 3) * (m + 13) ≤ Wb := (Nat.mul_le_mul_left _ he').trans htr
  rcases hR with rfl | rfl
  · have h1 := Nat.mul_le_mul_left 4 htot
    have h2 := Nat.mul_le_mul_left (4 * (m + 12)) htr'
    have h3 := Nat.mul_le_mul_left (c + 3) hS'
    nlinarith [Nat.zero_le (m * c), Nat.zero_le (m * m), Nat.zero_le (m * m * c),
      Nat.zero_le (m * W)]
  · have h1 := Nat.mul_le_mul_left 4 htot
    have h2 := Nat.mul_le_mul_left (4 * (m + 13)) htr'
    have h3 := Nat.mul_le_mul_left (c + 3) hS'
    nlinarith [Nat.zero_le (m * c), Nat.zero_le (m * m), Nat.zero_le (m * m * c),
      Nat.zero_le (m * W)]

/-- **The case `(2, 0)` with one large cross union is impossible** for `n ≥ 13` and
`R = n + 1, n + 2` (`k = 3, 4`). -/
theorem two_zero_case_absurd {n R b d u v W Wb : ℕ} (h13 : 13 ≤ n) (hR : R = n + 1 ∨ R = n + 2)
    (hB : TwoZeroBounds n R b d u v W Wb) : False := by
  obtain ⟨e, he⟩ : ∃ e, d + e = n + 1 := ⟨n + 1 - d, by have := hB.d_le; omega⟩
  have hne : n + 1 - d = e := by omega
  have hS0 : 4 * (u * v) ≤ (u + v) * (u + v) := by
    rcases le_total u v with h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (t * t)]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (t * t)]
  rcases Nat.lt_or_ge (R + 1) (u + v) with hq | hq
  · rcases hB.split with htr | ⟨-, hs, -⟩
    · rw [hne] at htr
      exact two_zero_quota h13 hR hB.three_le he hB.total hB.inside hB.low (hB.quota hq) htr
    · omega
  · have hS : 4 * (u * v) ≤ (R + 1) * (R + 1) := hS0.trans (Nat.mul_le_mul hq hq)
    rcases Nat.lt_or_ge b 5 with hb5 | hb5
    · exact two_zero_small_b h13 hR (by omega) hB.total hB.low hS
    · rcases hB.split with htr | ⟨htr, hs, hd1⟩
      · rw [hne] at htr
        exact two_zero_atomic h13 hR hb5 he hB.total hB.inside hB.three_d htr hS
      · rw [hne] at htr
        exact two_zero_attached h13 hR hb5 he hB.total htr hd1 hs hS0

end FranklHeightSix
