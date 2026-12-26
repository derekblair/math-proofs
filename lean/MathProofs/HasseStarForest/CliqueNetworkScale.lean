import MathProofs.HasseStarForest.CliqueNetworkRadix

/-!
# The parameter bounds as `f (k) · poly (N)`

Every bound of `CliqueNetworkRadix` is a polynomial in `k` and `N` with nonnegative
coefficients, so it is below a power of the scale `S = 2 (k + 1) (N + 1)²` (`scale`): the
radices are below `S ^ 1` (`B`), `S ^ 3` (`Amax`), `S ^ 5` (`C`), `S ^ 12` (`U`), `S ^ 6` (`H`),
`S ^ 13` (`P`), `S ^ 16` (`Q`) and `S ^ 30` (`W`); so, for `k ≥ 2`, the explicit network has at
most `S ^ 16` items, every size is at most `S ^ 38` and its total size at most `S ^ 54`.  Since
`S ^ a = 2 ^ a (k + 1) ^ a (N + 1) ^ (2a)` (`scale_pow`), these are `f (k) · poly (N)` in value,
with `f (k) = 2 ^ 16 (k + 1) ^ 16` for the number of items and `2 ^ 38 (k + 1) ^ 38` for the
sizes (`mkNetwork_card_le_poly`, `mkNetwork_d_le_poly`, `mkNetwork_sum_d_le_poly`): the
parameter bound of §4 of the record.  That the network can be *built* in `f (k) poly(N)` time is
written.
-/

namespace HasseStarForest.CliqueNetwork

open scoped BigOperators
open PartiteClique HasseStarForest.Cut

/-! ### Powers of a number `s ≥ 2` -/

section Powers

/-- A product of two numbers below powers of `s` is below the power of the sum. -/
theorem mul_le_pow_of_le_pow {s x y : ℕ} {a b c : ℕ} (h : a + b = c) (hx : x ≤ s ^ a)
    (hy : y ≤ s ^ b) : x * y ≤ s ^ c :=
  le_trans (Nat.mul_le_mul hx hy) (le_of_eq (by rw [← pow_add, h]))

/-- A number below `c` times `s ^ a`, with `c ≤ s`, is below `s ^ (a + 1)`. -/
theorem le_pow_succ_of_le_mul {s x c a : ℕ} (hc : c ≤ s) (hx : x ≤ c * s ^ a) :
    x ≤ s ^ (a + 1) :=
  le_trans hx (le_trans (Nat.mul_le_mul_right _ hc) (le_of_eq (pow_succ' s a).symm))

/-- The sum of two numbers below `s ^ a` is below `s ^ (a + 1)` when `s ≥ 2`. -/
theorem add_le_pow_of_le_pow {s x y : ℕ} (hs : 2 ≤ s) {a : ℕ} (hx : x ≤ s ^ a)
    (hy : y ≤ s ^ a) : x + y ≤ s ^ (a + 1) :=
  le_pow_succ_of_le_mul hs (by omega)

/-- `1` is below every power of a positive number. -/
theorem one_le_pow_of_two_le {s : ℕ} (hs : 2 ≤ s) (a : ℕ) : 1 ≤ s ^ a :=
  Nat.one_le_pow a s (by omega)

/-- Powers of a number `s ≥ 2` are ordered. -/
theorem pow_le_pow_of_le {s : ℕ} (hs : 2 ≤ s) {a b : ℕ} (h : a ≤ b) : s ^ a ≤ s ^ b :=
  Nat.pow_le_pow_right (by omega) h

end Powers

/-! ### The scale and the radices -/

section Scale

variable (k N : ℕ)

/-- The scale of the bounds: `2 (k + 1) (N + 1)²`. -/
def scale (k N : ℕ) : ℕ := 2 * (k + 1) * (N + 1) ^ 2

theorem scale_pow (k N a : ℕ) :
    (scale k N) ^ a = 2 ^ a * (k + 1) ^ a * (N + 1) ^ (2 * a) := by
  unfold scale
  rw [mul_pow, mul_pow, ← pow_mul]

theorem one_le_sq : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)

/-- `(k + 1) (N + 1)²` is at least `k + 1` and at least `(N + 1)²`. -/
theorem le_core : k + 1 ≤ (k + 1) * (N + 1) ^ 2 ∧ (N + 1) ^ 2 ≤ (k + 1) * (N + 1) ^ 2 :=
  ⟨Nat.le_mul_of_pos_right _ (one_le_sq N), Nat.le_mul_of_pos_left _ (by omega)⟩

theorem scale_eq : scale k N = 2 * ((k + 1) * (N + 1) ^ 2) := by
  unfold scale
  ring

theorem two_le_scale : 2 ≤ scale k N := by
  have := (le_core k N).1
  rw [scale_eq]
  omega

theorem sq_le_scale : (N + 1) ^ 2 ≤ scale k N := by
  have := (le_core k N).2
  rw [scale_eq]
  omega

theorem k_le_scale : k ≤ scale k N := by
  have := (le_core k N).1
  rw [scale_eq]
  omega

theorem N_sq_le_scale : N ^ 2 ≤ scale k N :=
  le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_le_scale k N)

theorem N_le_scale : N ≤ scale k N :=
  le_trans (le_trans (Nat.le_succ N) (Nat.le_self_pow (by norm_num) (N + 1))) (sq_le_scale k N)

/-- For `k ≥ 2` the scale is at least `6`. -/
theorem six_le_scale (hk : 2 ≤ k) : 6 ≤ scale k N := by
  have := (le_core k N).1
  rw [scale_eq]
  omega

theorem k_le_scale_pow1 : k ≤ (scale k N) ^ 1 := by rw [pow_one]; exact k_le_scale k N

theorem N_le_scale_pow1 : N ≤ (scale k N) ^ 1 := by rw [pow_one]; exact N_le_scale k N

theorem k_sq_le_scale_sq : k ^ 2 ≤ (scale k N) ^ 2 := Nat.pow_le_pow_left (k_le_scale k N) 2

theorem N_sq_le_scale_sq : N ^ 2 ≤ (scale k N) ^ 2 := Nat.pow_le_pow_left (N_le_scale k N) 2

theorem two_le_scale_pow1 : 2 ≤ (scale k N) ^ 1 := by rw [pow_one]; exact two_le_scale k N

/-- Raising the exponent of a bound. -/
theorem scale_lift {x a : ℕ} (b : ℕ) (hx : x ≤ (scale k N) ^ a) (h : a ≤ b) : x ≤ (scale k N) ^ b :=
  le_trans hx (pow_le_pow_of_le (two_le_scale k N) h)

theorem radixB_le : radixB k N ≤ (scale k N) ^ 1 := by
  have h1 : k * N ^ 2 ≤ k * (N + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h2 := one_le_sq N
  have h3 : (k + 1) * (N + 1) ^ 2 = k * (N + 1) ^ 2 + (N + 1) ^ 2 := by ring
  rw [pow_one, scale_eq]
  unfold radixB
  omega

theorem radixA_le : radixA k N ≤ (scale k N) ^ 3 := by
  have h1 : radixB k N * N ≤ (scale k N) ^ 2 :=
    mul_le_pow_of_le_pow rfl (radixB_le k N) (N_le_scale_pow1 k N)
  unfold radixA
  exact add_le_pow_of_le_pow (two_le_scale k N) h1 (N_sq_le_scale_sq k N)

theorem radixC_le : radixC k N ≤ (scale k N) ^ 5 := by
  have h1 : k * radixA k N ≤ (scale k N) ^ 4 :=
    mul_le_pow_of_le_pow rfl (k_le_scale_pow1 k N) (radixA_le k N)
  unfold radixC
  exact add_le_pow_of_le_pow (two_le_scale k N) h1 (one_le_pow_of_two_le (two_le_scale k N) 4)

theorem one_add_radixC_le : 1 + radixC k N ≤ (scale k N) ^ 6 :=
  add_le_pow_of_le_pow (two_le_scale k N) (one_le_pow_of_two_le (two_le_scale k N) 5)
    (radixC_le k N)

theorem one_add_radixC_mul_radixA_le : (1 + radixC k N) * radixA k N ≤ (scale k N) ^ 9 :=
  mul_le_pow_of_le_pow rfl (one_add_radixC_le k N) (radixA_le k N)

theorem radixU_le : radixU k N ≤ (scale k N) ^ 12 := by
  have h1 : k ^ 2 * ((1 + radixC k N) * radixA k N) ≤ (scale k N) ^ 11 :=
    mul_le_pow_of_le_pow rfl (k_sq_le_scale_sq k N) (one_add_radixC_mul_radixA_le k N)
  unfold radixU
  rw [mul_assoc]
  exact add_le_pow_of_le_pow (two_le_scale k N) h1 (one_le_pow_of_two_le (two_le_scale k N) 11)

theorem radixU_add_one_le : radixU k N + 1 ≤ (scale k N) ^ 13 :=
  add_le_pow_of_le_pow (two_le_scale k N) (radixU_le k N)
    (one_le_pow_of_two_le (two_le_scale k N) 12)

theorem radixP_le : radixP k N ≤ (scale k N) ^ 13 := by
  have h1 : k * ((1 + radixC k N) * radixA k N) ≤ (scale k N) ^ 12 :=
    scale_lift k N 12 (mul_le_pow_of_le_pow rfl (k_le_scale_pow1 k N) (one_add_radixC_mul_radixA_le k N)) (by omega)
  unfold radixP
  rw [mul_assoc]
  exact add_le_pow_of_le_pow (two_le_scale k N) (radixU_le k N) h1

theorem radixQ_le (hk : 2 ≤ k) : radixQ k N ≤ (scale k N) ^ 16 := by
  have h0 : 1 ≤ (scale k N) ^ 15 := one_le_pow_of_two_le (two_le_scale k N) 15
  have h1 : k ^ 2 * N ^ 2 ≤ (scale k N) ^ 15 :=
    scale_lift k N 15 (mul_le_pow_of_le_pow rfl (k_sq_le_scale_sq k N) (N_sq_le_scale_sq k N)) (by omega)
  have h2 : k ^ 2 * (radixU k N + 1) ≤ (scale k N) ^ 15 :=
    mul_le_pow_of_le_pow rfl (k_sq_le_scale_sq k N) (radixU_add_one_le k N)
  have h3 : 2 * k ^ 2 * N ≤ (scale k N) ^ 15 :=
    scale_lift k N 15 (mul_le_pow_of_le_pow rfl (mul_le_pow_of_le_pow rfl (two_le_scale_pow1 k N) (k_sq_le_scale_sq k N))
      (N_le_scale_pow1 k N)) (by omega)
  have h4 : k * N ≤ (scale k N) ^ 15 :=
    scale_lift k N 15 (mul_le_pow_of_le_pow rfl (k_le_scale_pow1 k N) (N_le_scale_pow1 k N)) (by omega)
  have h6 := six_le_scale k N hk
  unfold radixQ
  exact le_pow_succ_of_le_mul (c := 5) (by omega) (by omega)

theorem radixW_le (hk : 2 ≤ k) : radixW k N ≤ (scale k N) ^ 30 := by
  have h1 : radixQ k N * radixP k N ≤ (scale k N) ^ 29 :=
    mul_le_pow_of_le_pow rfl (radixQ_le k N hk) (radixP_le k N)
  unfold radixW
  exact add_le_pow_of_le_pow (two_le_scale k N) h1 (one_le_pow_of_two_le (two_le_scale k N) 29)

theorem radixH_le (hk : 2 ≤ k) : radixH k N ≤ (scale k N) ^ 6 := by
  have hk2 : 2 * k ^ 2 ≤ (scale k N) ^ 3 := mul_le_pow_of_le_pow rfl (two_le_scale_pow1 k N) (k_sq_le_scale_sq k N)
  have h1 : 2 * k ^ 2 * N ^ 2 ≤ (scale k N) ^ 5 := mul_le_pow_of_le_pow rfl hk2 (N_sq_le_scale_sq k N)
  have h2 : 2 * k ^ 2 ≤ (scale k N) ^ 5 := scale_lift k N 5 hk2 (by omega)
  have h6 := six_le_scale k N hk
  have h3 : 3 ≤ (scale k N) ^ 5 := scale_lift k N 5 (a := 1) (by rw [pow_one]; omega) (by omega)
  unfold radixH
  exact le_pow_succ_of_le_mul (c := 3) (by omega) (by omega)

theorem radixH_add_le (hk : 2 ≤ k) : radixH k N + 2 * k ^ 2 + k ≤ (scale k N) ^ 7 := by
  have h1 := radixH_le k N hk
  have h2 : 2 * k ^ 2 ≤ (scale k N) ^ 6 :=
    scale_lift k N 6 (mul_le_pow_of_le_pow rfl (two_le_scale_pow1 k N) (k_sq_le_scale_sq k N)) (by omega)
  have h3 : k ≤ (scale k N) ^ 6 := scale_lift k N 6 (k_le_scale_pow1 k N) (by omega)
  have h6 := six_le_scale k N hk
  exact le_pow_succ_of_le_mul (c := 3) (by omega) (by omega)

end Scale

/-! ### The bounds for the explicit network -/

section Network

variable {k : ℕ} (G : PartiteGraph k)

/-- **The number of items**: at most `scale ^ 16`. -/
theorem mkNetwork_card_le_scale (hk : 2 ≤ k) :
    Fintype.card (mkNetwork G hk).Item ≤ (scale k G.N) ^ 16 :=
  le_trans (mkNetwork_card_le G hk) (radixQ_le k G.N hk)

/-- **The bound on every size**, `W (H + 2m + k) + P`, is at most `scale ^ 38`. -/
theorem mkNetwork_sizeBound_le (hk : 2 ≤ k) :
    radixW k G.N * (radixH k G.N + 2 * (mkNetwork G hk).m + k) + radixP k G.N ≤
      (scale k G.N) ^ 38 := by
  have hm : (mkNetwork G hk).m ≤ k ^ 2 := mkShape_m_le G hk
  have hH := radixH_add_le k G.N hk
  have h1 : radixH k G.N + 2 * (mkNetwork G hk).m + k ≤ (scale k G.N) ^ 7 :=
    by omega
  have h2 : radixW k G.N * (radixH k G.N + 2 * (mkNetwork G hk).m + k) ≤ (scale k G.N) ^ 37 :=
    mul_le_pow_of_le_pow (a := 30) (b := 7) rfl (radixW_le k G.N hk) h1
  have h3 : radixP k G.N ≤ (scale k G.N) ^ 37 := scale_lift k G.N 37 (radixP_le k G.N) (by omega)
  exact add_le_pow_of_le_pow (two_le_scale k G.N) h2 h3

/-- **Every size**: at most `scale ^ 38`. -/
theorem mkNetwork_d_le_scale (hk : 2 ≤ k) (e : (mkNetwork G hk).Item) :
    (mkNetwork G hk).d e ≤ (scale k G.N) ^ 38 :=
  le_trans (mkNetwork_d_le G hk e) (mkNetwork_sizeBound_le G hk)

/-- **The total size**: at most `scale ^ 54`. -/
theorem mkNetwork_sum_d_le_scale (hk : 2 ≤ k) :
    (∑ e : (mkNetwork G hk).Item, (mkNetwork G hk).d e) ≤ (scale k G.N) ^ 54 :=
  le_trans (mkNetwork_sum_d_le G hk)
    (mul_le_pow_of_le_pow (a := 16) (b := 38) rfl (radixQ_le k G.N hk)
      (mkNetwork_sizeBound_le G hk))

/-! ### The bounds as `f (k) · poly (N)` -/

/-- **The number of items is at most `2 ^ 16 (k + 1) ^ 16 (N + 1) ^ 32`.** -/
theorem mkNetwork_card_le_poly (hk : 2 ≤ k) :
    Fintype.card (mkNetwork G hk).Item ≤ 2 ^ 16 * (k + 1) ^ 16 * (G.N + 1) ^ 32 := by
  have h := mkNetwork_card_le_scale G hk
  rwa [scale_pow] at h

/-- **Every size is at most `2 ^ 38 (k + 1) ^ 38 (N + 1) ^ 76`.** -/
theorem mkNetwork_d_le_poly (hk : 2 ≤ k) (e : (mkNetwork G hk).Item) :
    (mkNetwork G hk).d e ≤ 2 ^ 38 * (k + 1) ^ 38 * (G.N + 1) ^ 76 := by
  have h := mkNetwork_d_le_scale G hk e
  rwa [scale_pow] at h

/-- **The total size is at most `2 ^ 54 (k + 1) ^ 54 (N + 1) ^ 108`.** -/
theorem mkNetwork_sum_d_le_poly (hk : 2 ≤ k) :
    (∑ e : (mkNetwork G hk).Item, (mkNetwork G hk).d e) ≤
      2 ^ 54 * (k + 1) ^ 54 * (G.N + 1) ^ 108 := by
  have h := mkNetwork_sum_d_le_scale G hk
  rwa [scale_pow] at h

end Network

end HasseStarForest.CliqueNetwork
