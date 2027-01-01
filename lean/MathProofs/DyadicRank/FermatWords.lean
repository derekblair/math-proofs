import MathProofs.DyadicRank.Bits
import MathProofs.DyadicRank.Transform

/-! Words modulo `2^K+1` with the full-adder count of `Bits`. Subtraction
uses two adders, like `Bits.plus`. Multiplying by a power of two splits
the shifted word at bit `K` and subtracts the high part, since
`2^K = -1`. A butterfly of the transform costs at most `8(K+2)` cells.
Shifts, wiring and word selection are separate from the count. -/
namespace DyadicRank.Fermat
open Bits

/-- `x - y` modulo `p`: add the complement of `y` and one, then add `p`
back when `x < y`. Both adders are charged. -/
def minus (b p x y : ℕ) :=
  let s := adc (b+1) x (2^(b+1) - 1 - y) 1
  let t := adc (b+1) (s.1 % 2^(b+1)) p 0
  (if 2^(b+1) ≤ s.1 then s.1 % 2^(b+1) else t.1 % 2^(b+1), s.2 + t.2)

section
variable {p : ℕ} [NeZero p]

omit [NeZero p] in
theorem val_of_cast {r : ℕ} {z : ZMod p} (hr : r < p) (h : (r : ZMod p) = z) : z.val = r := by
  rw [← h, ZMod.val_cast_of_lt hr]

theorem minus_spec (b : ℕ) (hp : p ≤ 2^b) (x y : ZMod p) :
    minus b p x.val y.val = ((x - y).val, 2 * (b+1)) := by
  have hx := x.val_lt
  have hy := y.val_lt
  have ht : 2^(b+1) = 2^b * 2 := pow_succ _ _
  have h₁ := adc_spec (b+1) x.val (2^(b+1) - 1 - y.val) 1 (by omega) (by omega) (by decide)
  simp only [minus, h₁]
  have h₂ := adc_spec (b+1) ((x.val + (2^(b+1) - 1 - y.val) + 1) % 2^(b+1)) p 0
    (Nat.mod_lt _ (by positivity)) (by omega) (by decide)
  rw [h₂]
  by_cases h : y.val ≤ x.val
  · rw [ite_eq_left (by omega)]
    have e : (x.val + (2^(b+1) - 1 - y.val) + 1) % 2^(b+1) = x.val - y.val := by
      rw [show x.val + (2^(b+1) - 1 - y.val) + 1 = x.val - y.val + 2^(b+1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    congr 1
    · exact (val_of_cast (by omega) (by rw [Nat.cast_sub h, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val])).symm
    · ring
  · rw [ite_eq_right (by omega)]
    have e : (x.val + (2^(b+1) - 1 - y.val) + 1) % 2^(b+1) = x.val + (2^(b+1) - y.val) := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e]
    have e₂ : (x.val + (2^(b+1) - y.val) + p + 0) % 2^(b+1) = x.val + p - y.val := by
      rw [show x.val + (2^(b+1) - y.val) + p + 0 = x.val + p - y.val + 2^(b+1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e₂]
    congr 1
    · refine (val_of_cast (by omega) ?_).symm
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · ring

theorem plus_cast (b : ℕ) (hp : p ≤ 2^b) (x y : ZMod p) :
    ((plus b p x.val y.val).1 : ZMod p) = x + y := by
  rw [plus_spec b hp, ZMod.natCast_zmod_val]

theorem minus_cast (b : ℕ) (hp : p ≤ 2^b) (x y : ZMod p) :
    ((minus b p x.val y.val).1 : ZMod p) = x - y := by
  rw [minus_spec b hp, ZMod.natCast_zmod_val]

end

section
variable (K : ℕ)

theorem fermat_le : 2^K + 1 ≤ 2^(K+1) := by
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := K)
  omega

theorem two_pow_eq : (2 : ZMod (2^K+1)) ^ K = -1 := by
  have h := ZMod.natCast_self (2^K+1)
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

theorem two_pow_double : (2 : ZMod (2^K+1)) ^ (2*K) = 1 := by
  rw [pow_mul', two_pow_eq]
  norm_num

theorem two_pow_mod (e : ℕ) : (2 : ZMod (2^K+1)) ^ e = 2 ^ (e % (2*K)) := by
  conv_lhs => rw [← Nat.div_add_mod e (2*K), pow_add, pow_mul, two_pow_double, one_pow, one_mul]

/-- A word `S` with `S / 2^K ≤ 2^K`, modulo `2^K+1`: its low `K` bits minus the
rest, since `2^K = -1`. -/
def fold (S : ℕ) := minus (K+1) (2^K+1) (S % 2^K) (S / 2^K)

theorem fold_spec (S : ℕ) (hS : S / 2^K < 2^K + 1) :
    fold K S = ((S : ZMod (2^K+1)).val, 2 * (K+2)) := by
  have hlo : S % 2^K < 2^K + 1 := by
    have := Nat.mod_lt S (show 0 < 2^K by positivity)
    omega
  have key : (((S % 2^K : ℕ) : ZMod (2^K+1)) - ((S / 2^K : ℕ) : ZMod (2^K+1))) =
      (S : ZMod (2^K+1)) := by
    have e := congrArg (fun n : ℕ => (n : ZMod (2^K+1))) (Nat.div_add_mod S (2^K))
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, two_pow_eq] at e
    rw [← e]
    ring
  unfold fold
  rw [← ZMod.val_cast_of_lt hlo, ← ZMod.val_cast_of_lt hS, minus_spec (K+1) (fermat_le K), key]

/-- `x·2^j` modulo `2^K+1` for `j < K`. -/
def shiftLow (j x : ℕ) := fold K (x * 2^j)

/-- `x·2^e` modulo `2^K+1`, using `2^(2K) = 1` and `2^K = -1`. -/
def shift (e x : ℕ) :=
  if e % (2*K) < K then shiftLow K (e % (2*K)) x
  else
    let y := shiftLow K (e % (2*K) - K) x
    let z := minus (K+1) (2^K+1) 0 y.1
    (z.1, y.2 + z.2)

theorem shiftLow_spec (j : ℕ) (hj : j < K) (x : ZMod (2^K+1)) :
    shiftLow K j x.val = ((x * 2^j).val, 2 * (K+2)) := by
  have hx : x.val ≤ 2^K := by have := x.val_lt; omega
  have hhi : (x.val * 2^j) / 2^K < 2^K + 1 := by
    have h2 : 2^j < 2^K := Nat.pow_lt_pow_right (by decide) hj
    have : (x.val * 2^j) / 2^K ≤ 2^j :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right (2^j) hx)
    omega
  unfold shiftLow
  rw [fold_spec K _ hhi]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem shift_spec (hK : 0 < K) (e : ℕ) (x : ZMod (2^K+1)) :
    (shift K e x.val).1 = (x * 2^e).val ∧ (shift K e x.val).2 ≤ 4 * (K+2) := by
  have hm : e % (2*K) < 2*K := Nat.mod_lt _ (by omega)
  unfold shift
  split
  next h =>
    rw [shiftLow_spec K _ h, two_pow_mod K e]
    exact ⟨rfl, by omega⟩
  next h =>
    obtain ⟨r, hr⟩ : ∃ r, e % (2*K) = r + K := ⟨e % (2*K) - K, by omega⟩
    rw [hr, Nat.add_sub_cancel]
    have h₁ := shiftLow_spec K r (by omega) x
    have h₂ := minus_spec (K+1) (fermat_le K) (0 : ZMod (2^K+1)) (x * 2^r)
    rw [ZMod.val_zero] at h₂
    simp only [h₁, h₂]
    refine ⟨?_, by omega⟩
    rw [two_pow_mod K e, hr, pow_add, two_pow_eq]
    congr 1
    ring

/-- One butterfly at the root `2^σ`: `u ± 2^(σe) v`. -/
def butterfly (σ e : ℕ) (u v : ZMod (2^K+1)) : (ZMod (2^K+1) × ZMod (2^K+1)) × ℕ :=
  let t := shift K (σ * e) v.val
  let a := plus (K+1) (2^K+1) u.val t.1
  let d := minus (K+1) (2^K+1) u.val t.1
  (((a.1 : ZMod (2^K+1)), (d.1 : ZMod (2^K+1))), t.2 + a.2 + d.2)

theorem butterfly_spec (hK : 0 < K) (σ e : ℕ) (u v : ZMod (2^K+1)) :
    (butterfly K σ e u v).1 = (u + (2^σ)^e * v, u - (2^σ)^e * v) ∧
      (butterfly K σ e u v).2 ≤ 8 * (K+2) := by
  obtain ⟨h₁, h₂⟩ := shift_spec K hK (σ * e) v
  unfold butterfly
  simp only [h₁]
  rw [plus_spec (K+1) (fermat_le K), minus_spec (K+1) (fermat_le K), ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ← pow_mul, mul_comm v]
  exact ⟨rfl, by omega⟩

end

end DyadicRank.Fermat
