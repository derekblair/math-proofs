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

/-- A product of two numbers below powers of `s` is below the sum of the powers. -/
theorem mul_le_pow_of_le_pow {s x y : ℕ} {a b c : ℕ} (h : a + b = c) (hx : x ≤ s ^ a)
    (hy : y ≤ s ^ b) : x * y ≤ s ^ c :=
  le_trans (Nat.mul_le_mul hx hy) (le_of_eq (by rw [pow_add, h]))

/-- The sum of two numbers below `s ^ a` is below `s ^ (a + 1)` when `s ≥ 2`. -/
theorem add_le_pow_of_le_pow {s x y : ℕ} (hs : 2 ≤ s) {a : ℕ} (hx : x ≤ s ^ a)
    (hy : y ≤ s ^ a) : x + y ≤ s ^ (a + 1) := by
  have h1 := Nat.mul_le_mul_left (s ^ a) hs
  rw [← pow_succ]
  omega

/-- `1` is below every positive power. -/
theorem one_le_pow_of_two_le {s : ℕ} (hs : 2 ≤ s) (a : ℕ) : 1 ≤ s ^ a :=
  Nat.one_le_pow (by omega) a

/-- The sum of at most `s` numbers below `s ^ a` is below `s ^ (a + 1)`. -/
theorem sum_le_pow_of_le_pow {s : ℕ} {ι : Type*} (t : Finset ι) {x : ι → ℕ} {a : ℕ}
    (hst : t.card ≤ s) (hx : ∀ i ∈ t, x i ≤ s ^ a) : ∑ i ∈ t, x i ≤ s ^ (a + 1) := by
  calc
    ∑ i ∈ t, x i ≤ ∑ _i ∈ t, s ^ a := Finset.sum_le_sum hx
    _ = t.card * s ^ a := by simp
    _ ≤ s * s ^ a := Nat.mul_le_mul_right _ hst
    _ = s ^ (a + 1) := (pow_succ s a).symm

/-- `k ^ 2` times a number below `s ^ a` is below `s ^ (a + 2)` when `k ≤ s`. -/
theorem mul_sq_le_pow_of_le_pow {s k x : ℕ} (hk : k ≤ s) {a : ℕ} (hx : x ≤ s ^ a) :
    k ^ 2 * x ≤ s ^ (a + 2) :=
  mul_le_pow_of_le_pow (by omega) (Nat.pow_le_pow_left hk 2) hx

end Powers

/-! ### The scale and the radices -/

section Scale

variable (k N : ℕ)

/-- The scale of the bounds: `2 (k + 1) (N + 1)²`. -/
def scale (k N : ℕ) : ℕ := 2 * (k + 1) * (N + 1) ^ 2

theorem scale_pow (k N a : ℕ) :
    (scale k N) ^ a = 2 ^ a * (k + 1) ^ a * (N + 1) ^ (2 * a) := by
  unfold scale
  rw [mul_pow, mul_pow, pow_mul]

theorem two_le_scale : 2 ≤ scale k N := by
  unfold scale
  have h2 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow (by omega) 2
  have h := Nat.mul_le_mul_left (2 * (k + 1)) h2
  simp only [mul_one] at h
  omega

theorem sq_le_scale : (N + 1) ^ 2 ≤ scale k N := by
  unfold scale
  have h1 : (N + 1) * 1 ≤ (N + 1) * (N + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.one_le_pow (by omega) 2)
  simp only [mul_one] at h1
  have h3 : 2 * (k + 1) * (N + 1) ^ 2 = (k + 1) * (N + 1) ^ 2 + (k + 1) * (N + 1) ^ 2 := by ring
  rw [h3]
  exact le_trans h1 (Nat.le_add_right _ _)

theorem k_le_scale : k ≤ scale k N := by
  refine le_trans (show k ≤ k + 1 by omega) ?_
  refine le_trans (show k + 1 ≤ (k + 1) * (N + 1) ^ 2 by
    have h2 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow (by omega) 2
    simpa using Nat.mul_le_mul_left (k + 1) h2) ?_
  unfold scale
  rw [show 2 * (k + 1) * (N + 1) ^ 2 = (k + 1) * (N + 1) ^ 2 + (k + 1) * (N + 1) ^ 2 by ring]
  exact Nat.le_add_right _ _

theorem N_le_scale : N ≤ scale k N :=
  le_trans (by omega)
    (le_trans (show N + 1 ≤ (N + 1) ^ 2 from
      Nat.le_mul_of_pos_right (N + 1) (n := N + 1) (by omega)) (sq_le_scale k N))

theorem N_sq_le_scale : N ^ 2 ≤ scale k N :=
  le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_le_scale k N)

/-- Powers of the scale are ordered. -/
theorem scale_pow_le_pow (a b : ℕ) (h : a ≤ b) : (scale k N) ^ a ≤ (scale k N) ^ b :=
  Nat.pow_le_pow_right (by have := two_le_scale k N; omega) h

theorem radixB_le : radixB k N ≤ (scale k N) ^ 1 := by
  have h1 : k * N ^ 2 ≤ k * (N + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h2 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow (by omega) 2
  unfold radixB scale
  have h3 : 2 * (k + 1) * (N + 1) ^ 2 = k * (N + 1) ^ 2 + (N + 1) ^ 2 := by ring
  rw [h3]
  exact add_le_add h1 h2

theorem radixA_le : radixA k N ≤ (scale k N) ^ 3 := by
  have h1 : radixB k N * N ≤ (scale k N) ^ 2 :=
    mul_le_pow_of_le_pow (a := 1) (b := 1) rfl (radixB_le k N) (N_le_scale k N)
  have h2 : N ^ 2 ≤ (scale k N) ^ 2 :=
    le_trans (N_sq_le_scale k N) (scale_pow_le_pow k N 1 2 (by omega))
  unfold radixA
  exact add_le_pow_of_le_pow (two_le_scale k N) h1 h2

theorem radixC_le : radixC k N ≤ (scale k N) ^ 5 := by
  have h1 : k * radixA k N ≤ (scale k N) ^ 4 :=
    mul_le_pow_of_le_pow (a := 1) (b := 3) rfl (k_le_scale k N) (radixA_le k N)
  unfold radixC
  exact add_le_pow_of_le_pow (two_le_scale k N) h1 (one_le_pow_of_two_le (two_le_scale k N) 4)

theorem one_add_radixC_le : 1 + radixC k N ≤ (scale k N) ^ 6 :=
  add_le_pow_of_le_pow (two_le_scale k N) (one_le_pow_of_two_le (two_le_scale k N) 5)
    (radixC_le k N)

theorem one_add_radixC_mul_radixA_le : (1 + radixC k N) * radixA k N ≤ (scale k N) ^ 9 :=
  mul_le_pow_of_le_pow (a := 6) (b := 3) rfl (one_add_radixC_le k N) (radixA_le k N)

theorem radixU_le : radixU k N ≤ (scale k N) ^ 12 := by
  have h1 : k ^ 2 * ((1 + radixC k N) * radixA k N) ≤ (scale k N) ^ 11 :=
    mul_sq_le_pow_of_le_pow (k_le_scale k N) (one_add_radixC_mul_radixA_le k N)
  unfold radixU
  exact add_le_pow_of_le_pow (two_le_scale k N) h1 (one_le_pow_of_two_le (two_le_scale k N) 11)

theorem radixU_add_one_le : radixU k N + 1 ≤ (scale k N) ^ 13 :=
  add_le_pow_of_le_pow (two_le_scale k N) (radixU_le k N)
    (one_le_pow_of_two_le (two_le_scale k N) 12)

theorem radixP_le : radixP k N ≤ (scale k N) ^ 13 := by
  have h1 : k * ((1 + radixC k N) * radixA k N) ≤ (scale k N) ^ 12 :=
    le_trans (mul_le_pow_of_le_pow (a := 1) (b := 9) rfl (k_le_scale k N)
      (one_add_radixC_mul_radixA_le k N))
      (scale_pow_le_pow k N 10 12 (by omega))
  unfold radixP
  exact add_le_pow_of_le_pow (two_le_scale k N) (radixU_le k N) h1

/-- For `k ≥ 2` the scale is at least `6`, so it bounds the number of summands below. -/
theorem six_le_scale (hk : 2 ≤ k) : 6 ≤ scale k N := by
  unfold scale
  have h1 : 3 ≤ k + 1 := by omega
  have h2 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow (by omega) 2
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
  simp only [mul_one] at h
  omega

theorem radixQ_le (hk : 2 ≤ k) : radixQ k N ≤ (scale k N) ^ 16 := by
  have hs := two_le_scale k N
  have h01 : 2 ≤ (scale k N) ^ 1 := by simpa using hs
  have h0 : 1 ≤ (scale k N) ^ 15 := one_le_pow_of_two_le hs 15
  have h1 : k ^ 2 * N ^ 2 ≤ (scale k N) ^ 15 :=
    le_trans (mul_le_pow_of_le_pow (a := 2) (b := 2) rfl (Nat.pow_le_pow_left (k_le_scale k N) 2)
      (Nat.pow_le_pow_left (N_le_scale k N) 2)) (scale_pow_le_pow k N 4 15 (by omega))
  have h2 : k ^ 2 * (radixU k N + 1) ≤ (scale k N) ^ 15 :=
    le_trans (mul_sq_le_pow_of_le_pow (k_le_scale k N) (radixU_add_one_le k N))
      (scale_pow_le_pow k N (13 + 2) 15 (by omega))
  have hk2 : 2 * k ^ 2 ≤ (scale k N) ^ 3 :=
    mul_le_pow_of_le_pow (a := 1) (b := 2) rfl h01 (Nat.pow_le_pow_left (k_le_scale k N) 2)
  have h3 : 2 * k ^ 2 * N ≤ (scale k N) ^ 15 :=
    le_trans (mul_le_pow_of_le_pow (a := 3) (b := 1) rfl hk2 (N_le_scale k N))
      (scale_pow_le_pow k N 4 15 (by omega))
  have h4 : k * N ≤ (scale k N) ^ 15 :=
    le_trans (mul_le_pow_of_le_pow (a := 1) (b := 1) rfl (k_le_scale k N) (N_le_scale k N))
      (scale_pow_le_pow k N 2 15 (by omega))
  have hsum : radixQ k N = ∑ i : Fin 5,
      (![1, k ^ 2 * N ^ 2, k ^ 2 * (radixU k N + 1), 2 * k ^ 2 * N, k * N] : Fin 5 → ℕ) i := by
    unfold radixQ
    simp [Fin.sum_univ_succ, Fin.sum_univ_eq_sum_range] <;> omega
  rw [hsum]
  refine le_trans (sum_le_pow_of_le_pow (s := scale k N) (a := 15) _ ?_)
    (scale_pow_le_pow k N _ _ (by omega))
  · simp only [Finset.card_univ, Fintype.card_fin]
    have := six_le_scale k N hk
    omega
  intro i _
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4

theorem radixW_le (hk : 2 ≤ k) : radixW k N ≤ (scale k N) ^ 30 := by
  have h1 : radixQ k N * radixP k N ≤ (scale k N) ^ 29 :=
    mul_le_pow_of_le_pow (a := 16) (b := 13) rfl (radixQ_le k N hk) (radixP_le k N)
  unfold radixW
  exact add_le_pow_of_le_pow (two_le_scale k N) h1 (one_le_pow_of_two_le (two_le_scale k N) 29)

theorem radixH_le (hk : 2 ≤ k) : radixH k N ≤ (scale k N) ^ 6 := by
  have hs := two_le_scale k N
  have h01 : 2 ≤ (scale k N) ^ 1 := by simpa using hs
  have hk2 : 2 * k ^ 2 ≤ (scale k N) ^ 3 :=
    mul_le_pow_of_le_pow (a := 1) (b := 2) rfl h01 (Nat.pow_le_pow_left (k_le_scale k N) 2)
  have h1 : 2 * k ^ 2 * N ^ 2 ≤ (scale k N) ^ 5 :=
    le_trans (mul_le_pow_of_le_pow (a := 3) (b := 2) rfl hk2 (Nat.pow_le_pow_left (N_le_scale k N) 2))
      (scale_pow_le_pow k N 5 5 (by omega))
  have h2 : 2 * k ^ 2 ≤ (scale k N) ^ 5 := le_trans hk2 (scale_pow_le_pow k N 3 5 (by omega))
  have h3 : 3 ≤ (scale k N) ^ 5 :=
    le_trans (le_trans (by omega) (six_le_scale k N hk)) (scale_pow_le_pow k N 1 5 (by omega))
  have hsum : radixH k N =
      ∑ i : Fin 3, (![2 * k ^ 2 * N ^ 2, 2 * k ^ 2, 3] : Fin 3 → ℕ) i := by
    unfold radixH
    simp [Fin.sum_univ_succ, Fin.sum_univ_eq_sum_range] <;> omega
  rw [hsum]
  refine le_trans (sum_le_pow_of_le_pow (s := scale k N) (a := 5) _ ?_)
    (scale_pow_le_pow k N _ _ (by omega))
  · simp only [Finset.card_univ, Fintype.card_fin]
    have := six_le_scale k N hk
    omega
  intro i _
  fin_cases i
  · simpa using h1
  · simpa using h2
  · simpa using h3

theorem radixH_add_le (hk : 2 ≤ k) : radixH k N + 2 * k ^ 2 + k ≤ (scale k N) ^ 7 := by
  have hs := two_le_scale k N
  have h01 : 2 ≤ (scale k N) ^ 1 := by simpa using hs
  have h2 : 2 * k ^ 2 ≤ (scale k N) ^ 6 :=
    le_trans (mul_le_pow_of_le_pow (a := 1) (b := 2) rfl h01 (Nat.pow_le_pow_left (k_le_scale k N) 2))
      (scale_pow_le_pow k N 3 6 (by omega))
  have hsum : radixH k N + 2 * k ^ 2 + k =
      ∑ i : Fin 3, (![radixH k N, 2 * k ^ 2, k] : Fin 3 → ℕ) i := by
    simp [Fin.sum_univ_succ, Fin.sum_univ_eq_sum_range] <;> omega
  rw [hsum]
  refine le_trans (sum_le_pow_of_le_pow (s := scale k N) (a := 6) _ ?_)
    (scale_pow_le_pow k N _ _ (by omega))
  · simp only [Finset.card_univ, Fintype.card_fin]
    have := six_le_scale k N hk
    omega
  intro i _
  fin_cases i
  · simpa using radixH_le k N hk
  · simpa using h2
  · simpa using le_trans (k_le_scale k N) (scale_pow_le_pow k N 1 6 (by omega))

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
    le_trans (Nat.add_le_add_right (Nat.add_le_add_left hm (radixH k G.N)) k)
      (by have := hH; omega)
  have h2 : radixW k G.N * (radixH k G.N + 2 * (mkNetwork G hk).m + k) ≤ (scale k G.N) ^ 37 :=
    mul_le_pow_of_le_pow (a := 30) (b := 7) rfl (radixW_le k G.N hk) h1
  have h3 : radixP k G.N ≤ (scale k G.N) ^ 38 :=
    le_trans (radixP_le k G.N) (scale_pow_le_pow k G.N 13 38 (by omega))
  exact add_le_pow_of_le_pow (two_le_scale k G.N) h2 h3

/-- **Every size**: at most `scale ^ 38`. -/
theorem mkNetwork_d_le_scale (hk : 2 ≤ k) (e : (mkNetwork G hk).Item) :
    (mkNetwork G hk).d e ≤ (scale k G.N) ^ 38 :=
  le_trans (mkNetwork_d_le G hk e) (mkNetwork_sizeBound_le G hk)

/-- **The total size**: at most `scale ^ 54`. -/
theorem mkNetwork_sum_d_le_scale (hk : 2 ≤ k) :
    (∑ e : (mkNetwork G hk).Item, (mkNetwork G hk).d e) ≤ (scale k G.N) ^ 54 :=
  le_trans (mkNetwork_sum_d_le G hk)
    (mul_le_pow_of_le_pow (a := 16) (b := 38) rfl (mkNetwork_card_le_scale G hk)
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
