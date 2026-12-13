import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The case `(p, q) = (1, 1)`: arithmetic (`s4/ONE-EXCEPTION.md`, `s5/S5-ONE-EXCEPTION.md`, `q = 1`)

In the case `(p, q) = (1, 1)` of the band `|F| = 4n + 2k` (`k = 3, 4`), `N10 = n + k`,
`N01 = n + k - 1` and `N00 = n + 1`, and the members containing `x` and `y` are the staircase and
one more member `E`, which misses `b ≥ 3` points. The structural lemmas (`Band/OneOne.lean`) reduce
the case to the integer facts `OneOneBounds`, with `R = n + k - 1`:

* `u ≥ 1` and `v`, the members of `F10` and `F01` inside `E`;
* `d`, the members of `F00` inside `E`, of total size `w_d ≥ max(3d, (d - 1)²)`;
* `W` and `W_t`, the trace of `F00` on `E` and its total size; `o` and `h0`, the points of the top
  `T00 = ⋃ F00` inside and outside `E`;
* **Vaughan's weight bound** `12n + o + h0 ≤ 3W_t`;
* **the first trim** (`F10` without `C_y`, and `F01`, `R` members each):
  `R W_t + 2uv ≤ h0 uv + 2R² + R(o + 2h0)`;
* **the second trim** (`F10` without `C_y` and one member inside `E`, and `F01` without `C_x`,
  `R - 1` members each): `(R - 1)W_t + 2(u - 1)v ≤ h0(u - 1)v + 2(R - 1)² + (R - 1)(o + 2h0)` and
  `(R - 1)W + 2(u - 1)v ≤ 2(R - 1)² + (R - 1)o`;
* **the top and the quotas**: `W ≥ w_d + o`, as the top meets `E` in `o` points; each of the other
  `n - d` members of `F00` not inside `E` meets `E` once if `2(u + v) > 2R + 1`, and twice if
  `6(u + v) > 7R + 4`;
* **incidence** for the `T` members of `F10 ∪ F01 ∪ F00` not inside `E`, and the split into an
  attached block (`u + v + b ≤ n`, `d ≤ 1`) or an atomic one (`κ = 1`).

`one_one_case_absurd` shows that these facts are inconsistent for `n ≥ 13` and `R = n + 2, n + 3`.

* Attached block (`one_one_attached`): for `b ≥ 5` incidence fails. For `b ≤ 4`,
  `4uv ≤ (n - 3)²` is too small for the first trim and Vaughan's bound.
* Atomic block: with `K = R + 1` and `X = W - o ≥ w_d`, the second trim gives
  `h0 X + 2(b - 1)(n + 1 - d) ≤ 2h0 K` (`one_one_key`), and with Vaughan's bound
  `24n + 2h0 + 3(h0 - 2)X ≤ 6h0 K + 4o` (`one_one_vkey`). Then `h0 = b - 1` (`one_one_low`),
  `h0 = b = 3` (`one_one_b3`), `h0 = b = 4` (`one_one_b4`) and `h0 = b ≥ 5` (`one_one_b5`) each
  contradict incidence, a quota or `(d - 1)² ≤ X`.
-/

namespace FranklHeightSix

/-- The integer facts of the case `(p, q) = (1, 1)` (`OneOne.bounds_of_inside`): `n` is the
universe size, `R = n + k - 1`, `b = |U \ E|`, `d = |D00|` with total size `wd`, `u`, `v` the
members of `F10`, `F01` inside `E`, `o` and `h0` the points of `T00 = ⋃ F00` inside and outside
`E`, `W` the trace of `F00` on `E`, `Wt` its total size, and `T` the number of members of
`F10 ∪ F01 ∪ F00` not inside `E`. -/
structure OneOneBounds (n R b d u v o h0 wd W Wt T : ℕ) : Prop where
  three_le : 3 ≤ b
  d_le : d + b + 1 ≤ n
  o_le : o + b + 2 ≤ n
  h0_le : h0 ≤ b
  u_pos : 1 ≤ u
  vaughan : 12 * n + o + h0 ≤ 3 * Wt
  total : R * Wt + u * v * 2 ≤ u * v * h0 + R * R * 2 + R * (o + 2 * h0)
  total_two : (R - 1) * Wt + (u - 1) * v * 2 ≤
    (u - 1) * v * h0 + (R - 1) * (R - 1) * 2 + (R - 1) * (o + 2 * h0)
  inside_two : (R - 1) * W + (u - 1) * v * 2 ≤ (R - 1) * (R - 1) * 2 + (R - 1) * o
  wd_three : 3 * d ≤ wd
  wd_sq : (d - 1) ^ 2 ≤ wd
  w_ge : wd + o ≤ W
  quota_one : 2 * R + 1 < 2 * (u + v) → wd + o + (n - d) ≤ W
  quota_two : 7 * R + 4 < 6 * (u + v) → wd + o + 2 * (n - d) ≤ W
  outside : T + (u + v + d) = n + 2 * (R + 1)
  incidence : (b - 2) * T ≤ b * (R + 3)
  split : (u + v + b ≤ n ∧ d ≤ 1) ∨
    ((b - 1) * T ≤ b * (R + 3) ∧ W + (b - 1) * (n + 1 - d) ≤ Wt ∧ b ≤ h0 + 1)

/-- Projection bounds for cells of sizes `R + 1` and `R`, `u ≤ (R + 1 - u) 2^0` and
`v ≤ (R - v) 2^0`, give `2(u + v) ≤ 2R + 1`. -/
theorem proj_quota_zero {R u v : ℕ} (hu : u ≤ (R + 1 - u) * 2 ^ 0) (hv : v ≤ (R - v) * 2 ^ 0) :
    2 * (u + v) ≤ 2 * R + 1 := by
  simp at hu hv; omega

/-- Projection bounds for cells of sizes `R + 1` and `R`, `u ≤ (R + 1 - u) 2^{g₁}` and
`v ≤ (R - v) 2^{g₂}` with `g₁ + g₂ ≤ 1`, give `6(u + v) ≤ 7R + 4`. -/
theorem proj_quota_one {R u v g₁ g₂ : ℕ} (hu : u ≤ (R + 1 - u) * 2 ^ g₁)
    (hv : v ≤ (R - v) * 2 ^ g₂) (hg : g₁ + g₂ ≤ 1) : 6 * (u + v) ≤ 7 * R + 4 := by
  rcases (show g₁ = 0 ∧ g₂ = 0 ∨ g₁ = 1 ∧ g₂ = 0 ∨ g₁ = 0 ∧ g₂ = 1 by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hu hv <;> omega

/-- **The second trim, inside `E` and in total.** From `R'X + 2P ≤ 2R'²` and
`R'(X + Y) + 2P ≤ hP + 2R'² + 2hR'`: `hX + 2Y ≤ 2h(R' + 2)`. -/
theorem one_one_key {R' X Y P h : ℕ} (hR : 0 < R') (hh : 2 ≤ h)
    (hin : R' * X + P * 2 ≤ R' * R' * 2)
    (htot : R' * (X + Y) + P * 2 ≤ h * P + R' * R' * 2 + 2 * h * R') :
    h * X + 2 * Y ≤ 2 * h * (R' + 2) := by
  obtain ⟨c, rfl⟩ : ∃ c, h = c + 2 := ⟨h - 2, by omega⟩
  have h1 := Nat.mul_le_mul_left c hin
  refine Nat.le_of_mul_le_mul_left (c := R') ?_ hR
  linarith

/-- **The second trim with Vaughan's bound.** From `R'X + 2P ≤ 2R'²`,
`R'W_t + 2P ≤ hP + 2R'² + R'(o + 2h)` and `12n + o + h ≤ 3W_t`:
`24n + 2h + 3(h - 2)X ≤ 6h(R' + 2) + 4o`. -/
theorem one_one_vkey {n R' X P h o Wt : ℕ} (hR : 0 < R') (hh : 2 ≤ h)
    (hin : R' * X + P * 2 ≤ R' * R' * 2)
    (htot : R' * Wt + P * 2 ≤ h * P + R' * R' * 2 + R' * (o + 2 * h))
    (hV : 12 * n + o + h ≤ 3 * Wt) :
    24 * n + 2 * h + 3 * (h - 2) * X ≤ 6 * h * (R' + 2) + 4 * o := by
  obtain ⟨c, rfl⟩ : ∃ c, h = c + 2 := ⟨h - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 := Nat.mul_le_mul_left c hin
  have h2 := Nat.mul_le_mul_left R' hV
  refine Nat.le_of_mul_le_mul_left (c := R') ?_ hR
  linarith

/-- The atomic block with `h0 = b - 1`. The key bound reads `X + 2(n + 1 - d) ≤ 2K`, so
`X ≤ 2d + 6` and the first quota is idle. For `h0 = 2, 3` Vaughan's bound fails; for `h0 ≥ 4`,
`d ≤ 5` and incidence fails. -/
theorem one_one_low {n K h d S T X o e : ℕ} (h13 : 13 ≤ n) (hK4 : K ≤ n + 4) (h2 : 2 ≤ h)
    (he : n + 1 = d + e) (ho : o + h + 3 ≤ n) (hX3 : 3 * d ≤ X) (hXsq : (d - 1) ^ 2 ≤ X)
    (hX1 : 2 * K < 2 * S + 1 → n + 2 * d ≤ X) (hK1 : h * X + 2 * (h * e) ≤ 2 * h * K)
    (hK2 : 24 * n + 2 * h + 3 * (h - 2) * X ≤ 6 * h * K + 4 * o)
    (hT : T + (S + d) = n + 2 * K) (hinc : h * T ≤ (h + 1) * (K + 2)) : False := by
  have hXe : X + 2 * e ≤ 2 * K := by
    refine Nat.le_of_mul_le_mul_left (c := h) ?_ (by omega)
    linarith
  have hS : 2 * S + 1 ≤ 2 * K := by
    by_contra hS
    have := hX1 (by omega)
    omega
  rcases (show h = 2 ∨ h = 3 ∨ 4 ≤ h by omega) with rfl | rfl | h4
  · norm_num at hK2
    omega
  · norm_num at hK2 hinc
    omega
  · have hd5 : d ≤ 5 := by
      by_contra hc
      obtain ⟨t, rfl⟩ : ∃ t, d = t + 6 := ⟨d - 6, by omega⟩
      rw [show t + 6 - 1 = t + 5 by omega] at hXsq
      have : X ≤ 2 * t + 18 := by omega
      nlinarith [Nat.zero_le (t * t)]
    have hT' : n + K + 1 ≤ T + d := by omega
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 4 := ⟨h - 4, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have h1 := Nat.mul_le_mul_left (j + 4) hT'
    have h2 := Nat.mul_le_mul_left (j + 4) hd5
    linarith [Nat.zero_le (j * m)]

/-- The atomic block with `h0 = b = 3`: Vaughan's bound gives `X ≤ 6`, so the first quota is idle,
`d ≤ 2`, and incidence fails. -/
theorem one_one_b3 {n K d S T X o : ℕ} (h13 : 13 ≤ n) (hK4 : K ≤ n + 4) (ho : o + 5 ≤ n)
    (hX3 : 3 * d ≤ X) (hX1 : 2 * K < 2 * S + 1 → n + 2 * d ≤ X)
    (hK2 : 24 * n + 6 + 3 * X ≤ 18 * K + 4 * o) (hT : T + (S + d) = n + 2 * K)
    (hinc : 2 * T ≤ 3 * (K + 2)) : False := by
  have hS : 2 * S + 1 ≤ 2 * K := by
    by_contra hS
    have := hX1 (by omega)
    omega
  omega

/-- The atomic block with `h0 = b = 4`: either quota contradicts the key bound and incidence;
otherwise incidence forces `d ≥ 6`, against `(d - 1)² ≤ X`. -/
theorem one_one_b4 {n K d S T X e : ℕ} (h13 : 13 ≤ n) (hK4 : K ≤ n + 4) (he : n + 1 = d + e)
    (hd : d + 5 ≤ n) (hXsq : (d - 1) ^ 2 ≤ X) (hX1 : 2 * K < 2 * S + 1 → n + 2 * d ≤ X)
    (hX2 : 7 * K < 6 * S + 3 → 2 * n + d ≤ X) (hK1 : 4 * X + 2 * (3 * e) ≤ 8 * K)
    (hT : T + (S + d) = n + 2 * K) (hinc : 3 * T ≤ 4 * (K + 2)) : False := by
  rcases Nat.lt_or_ge (7 * K) (6 * S + 3) with hS2 | hS2
  · have := hX2 hS2
    omega
  rcases Nat.lt_or_ge (2 * K) (2 * S + 1) with hS1 | hS1
  · have := hX1 hS1
    omega
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 6 := ⟨d - 6, by omega⟩
  rw [show t + 6 - 1 = t + 5 by omega] at hXsq
  have h1 : 2 * n ≤ 3 * t + 27 := by omega
  have h2 : 4 * X ≤ 2 * n + 6 * t + 62 := by omega
  nlinarith [Nat.zero_le (t * t)]

/-- The atomic block with `h0 = b ≥ 5`: either quota contradicts the key bound; otherwise
incidence forces `3n ≤ 4d + 10`, against `(d - 1)² ≤ X ≤ 2n + 8`. -/
theorem one_one_b5 {n K b d S T X e : ℕ} (h13 : 13 ≤ n) (hK4 : K ≤ n + 4) (hb : 5 ≤ b)
    (he : n + 1 = d + e) (hd : d + b + 1 ≤ n) (hXsq : (d - 1) ^ 2 ≤ X)
    (hX1 : 2 * K < 2 * S + 1 → n + 2 * d ≤ X) (hX2 : 7 * K < 6 * S + 3 → 2 * n + d ≤ X)
    (hK1 : b * X + 2 * ((b - 1) * e) ≤ 2 * b * K) (hT : T + (S + d) = n + 2 * K)
    (hinc : (b - 1) * T ≤ b * (K + 2)) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
  rw [show c + 5 - 1 = c + 4 by omega] at hK1 hinc
  have hKb : (c + 5) * K ≤ (c + 5) * (n + 4) := Nat.mul_le_mul_left _ hK4
  rcases Nat.lt_or_ge (7 * K) (6 * S + 3) with hS2 | hS2
  · have h1 := Nat.mul_le_mul_left (c + 5) (hX2 hS2)
    have h2 : (c + 4) * 7 ≤ (c + 4) * e := Nat.mul_le_mul_left _ (by omega)
    linarith [Nat.zero_le (c * d)]
  rcases Nat.lt_or_ge (2 * K) (2 * S + 1) with hS1 | hS1
  · have h1 := Nat.mul_le_mul_left (c + 5) (hX1 hS1)
    have h2 : (c + 4) * (n + 1) = (c + 4) * (d + e) := by rw [he]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    linarith [Nat.zero_le (c * m)]
  have hT' : n + K + 1 ≤ T + d := by omega
  have h1 := Nat.mul_le_mul_left (c + 4) hT'
  have h2 : c * (d + 1) ≤ c * n := Nat.mul_le_mul_left _ (by omega)
  have h3n : 3 * n ≤ 4 * d + 10 := by linarith
  have hX2K : X ≤ 2 * n + 8 := by
    have : (c + 5) * X ≤ (c + 5) * (2 * n + 8) := by linarith [Nat.zero_le ((c + 4) * e)]
    exact Nat.le_of_mul_le_mul_left this (by omega)
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hXsq
  have h7 := Nat.mul_le_mul_left t (show 7 ≤ t by omega)
  nlinarith

/-- **The atomic block.** -/
theorem one_one_atomic {n K b h d S T X o : ℕ} (h13 : 13 ≤ n) (hK4 : K ≤ n + 4) (hb : 3 ≤ b)
    (hh : h ≤ b) (hh1 : b ≤ h + 1) (hd : d + b + 1 ≤ n) (ho : o + b + 2 ≤ n)
    (hX3 : 3 * d ≤ X) (hXsq : (d - 1) ^ 2 ≤ X)
    (hX1 : 2 * K < 2 * S + 1 → n + 2 * d ≤ X) (hX2 : 7 * K < 6 * S + 3 → 2 * n + d ≤ X)
    (hK1 : h * X + 2 * ((b - 1) * (n + 1 - d)) ≤ 2 * h * K)
    (hK2 : 24 * n + 2 * h + 3 * (h - 2) * X ≤ 6 * h * K + 4 * o)
    (hT : T + (S + d) = n + 2 * K) (hinc : (b - 1) * T ≤ b * (K + 2)) : False := by
  obtain ⟨e, he⟩ : ∃ e, n + 1 = d + e := ⟨n + 1 - d, by omega⟩
  rw [show n + 1 - d = e by omega] at hK1
  rcases (show b = h + 1 ∨ b = h by omega) with rfl | rfl
  · rw [Nat.add_sub_cancel] at hK1 hinc
    exact one_one_low h13 hK4 (by omega) he (by omega) hX3 hXsq hX1 hK1 hK2 hT hinc
  · rcases (show b = 3 ∨ b = 4 ∨ 5 ≤ b by omega) with rfl | rfl | h5
    · exact one_one_b3 h13 hK4 (by omega) hX3 hX1 (by simpa using hK2) hT (by simpa using hinc)
    · exact one_one_b4 h13 hK4 he (by omega) hXsq hX1 hX2 (by simpa using hK1) hT
        (by simpa using hinc)
    · exact one_one_b5 h13 hK4 h5 he hd hXsq hX1 hX2 hK1 hT hinc

/-- **The attached block.** For `b ≥ 5` incidence fails. For `b ≤ 4`, `4uv ≤ (n - 3)²` is too
small for the first trim and Vaughan's bound. -/
theorem one_one_attached {n R b d S P o h0 Wt T : ℕ} (h13 : 13 ≤ n) (hR2 : n + 2 ≤ R)
    (hR3 : R ≤ n + 3) (hb : 3 ≤ b) (ho : o + b + 2 ≤ n) (hh0 : h0 ≤ b)
    (hV : 12 * n + o + h0 ≤ 3 * Wt)
    (ht1 : R * Wt + P * 2 ≤ P * h0 + R * R * 2 + R * (o + 2 * h0)) (hP : 4 * P ≤ S * S)
    (hatt : S + b ≤ n) (hd1 : d ≤ 1) (hT : T + (S + d) = n + 2 * (R + 1))
    (hinc : (b - 2) * T ≤ b * (R + 3)) : False := by
  rcases Nat.lt_or_ge b 5 with hb5 | hb5
  · have h3 := Nat.mul_le_mul_left R hV
    have hPh : P * h0 ≤ P * 4 := Nat.mul_le_mul_left _ (by omega)
    have hRh : R * h0 ≤ R * 4 := Nat.mul_le_mul_left _ (by omega)
    have hRR : R * R ≤ R * (n + 3) := Nat.mul_le_mul_left _ hR3
    have hRo : R * (o + 5) ≤ R * n := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have hSS : S * S ≤ (m + 10) * (m + 10) := Nat.mul_le_mul (by omega) (by omega)
    have hRm : (m + 15) * (m + 6) ≤ R * (m + 6) := Nat.mul_le_mul_right _ hR2
    linarith [Nat.zero_le (m * m)]
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
    rw [show c + 5 - 2 = c + 3 by omega] at hinc
    have h1 := Nat.mul_le_mul_left (c + 3) (show 2 * R + c + 6 ≤ T by omega)
    linarith [Nat.zero_le (c * R), Nat.zero_le (c * c)]

/-- **The case `(p, q) = (1, 1)` is impossible** for `n ≥ 13`: the integer facts `OneOneBounds`
with `R = n + 2` (`k = 3`) or `R = n + 3` (`k = 4`) are inconsistent. -/
theorem one_one_case_absurd {n R b d u v o h0 wd W Wt T : ℕ} (h13 : 13 ≤ n) (hR2 : n + 2 ≤ R)
    (hR3 : R ≤ n + 3) (hB : OneOneBounds n R b d u v o h0 wd W Wt T) : False := by
  have hb := hB.three_le
  have hd := hB.d_le
  rcases hB.split with ⟨hatt, hd1⟩ | ⟨hinc1, htr1, hh1⟩
  · refine one_one_attached (S := u + v) (P := u * v) h13 hR2 hR3 hb hB.o_le hB.h0_le hB.vaughan
      hB.total ?_ hatt hd1 hB.outside hB.incidence
    nlinarith [sq_nonneg ((u : ℤ) - v)]
  · have hh0 := hB.h0_le
    obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by have := hB.u_pos; omega⟩
    have ht2 := hB.total_two
    have hi2 := hB.inside_two
    simp only [Nat.add_sub_cancel] at ht2 hi2
    obtain ⟨X, rfl⟩ : ∃ X, W = X + o := ⟨W - o, by have := hB.w_ge; omega⟩
    have hin : R' * X + u' * v * 2 ≤ R' * R' * 2 := by linarith
    have hY := Nat.mul_le_mul_left R' htr1
    have hR' : 0 < R' := by omega
    have hK1 := one_one_key (Y := (b - 1) * (n + 1 - d)) (h := h0) hR' (by omega) hin
      (by linarith)
    have hK2 := one_one_vkey (n := n) (h := h0) hR' (by omega) hin (by linarith) hB.vaughan
    have hwd3 := hB.wd_three
    have hwd := hB.w_ge
    refine one_one_atomic (K := R' + 2) (S := u' + 1 + v) (X := X) (o := o) h13 (by omega) hb
      hh0 hh1 hd hB.o_le (by omega) (hB.wd_sq.trans (by omega)) (fun hS => ?_) (fun hS => ?_)
      hK1 hK2 (by have := hB.outside; omega) (by simpa using hinc1)
    · have := hB.quota_one (by omega)
      omega
    · have := hB.quota_two (by omega)
      omega

end FranklHeightSix
