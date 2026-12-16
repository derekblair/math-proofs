import MathProofs.PrescribedCDC.TailOps
import MathProofs.PrescribedCDC.TailGridFacts
import Mathlib.Tactic.Ring

/-!
# What the arithmetic of the thin-join test computes

Each statement describes one bit of a result in terms of bits of the
inputs. The operations are written with the primitive functions of
natural numbers, which agree definitionally with the usual notation.
Nothing here depends on the certificate.
-/

namespace MarkedTreeCut.FivePalette.Register.Tail
open Finset

set_option exponentiation.threshold 10000

theorem add_eq' (a b : ℕ) : Nat.add a b = a + b := rfl
theorem sub_eq' (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem mul_eq' (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem div_eq' (a b : ℕ) : Nat.div a b = a / b := rfl
theorem mod_eq' (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem pow_eq' (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem shiftRight_eq' (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem shiftLeft_eq' (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl

theorem ble_eq' (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b
  · exact (decide_eq_false (fun h' => by simp [Nat.ble_eq.mpr h'] at h)).symm
  · exact (decide_eq_true (Nat.ble_eq.mp h)).symm

theorem blt_eq' (a b : ℕ) : Nat.blt a b = decide (a < b) := ble_eq' (a+1) b

theorem beq_eq' (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · exact (decide_eq_false (Nat.ne_of_beq_eq_false h)).symm
  · exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm

theorem bool_rec_eq {α : Type} (x y : α) (b : Bool) :
    Bool.rec (motive := fun _ => α) x y b = if b then y else x := by cases b <;> rfl

/-! ## Copies at a fixed stride -/

/-- `1 + 2^d + … + 2^(d*(n-1))`. -/
def geomR (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 2 ^ d * geomR d n

theorem geomR_mul (d n : ℕ) : (2 ^ d - 1) * geomR d n + 1 = 2 ^ (d * n) := by
  obtain ⟨B, hB⟩ : ∃ B, 2 ^ d = B + 1 := ⟨2 ^ d - 1, by have := Nat.one_le_two_pow (n := d); omega⟩
  induction n with
  | zero => simp [geomR]
  | succ n ih =>
    rw [hB, Nat.add_sub_cancel] at ih
    rw [geomR, Nat.mul_succ, Nat.pow_add, ← ih, hB, Nat.add_sub_cancel]
    ring

theorem geom_eq {d : ℕ} (hd : 0 < d) (n : ℕ) : geom d n = geomR d n := by
  have pos : 0 < 2 ^ d - 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
    simp only [Nat.pow_one] at this
    omega
  unfold geom
  rw [sub_eq', sub_eq', pow_eq', pow_eq', mul_eq', div_eq', ← geomR_mul d n, Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ pos]

/-- A number below `2^d`, copied `n` times at a stride of `d` bits. -/
theorem rep_testBit {d x : ℕ} (hx : x < 2 ^ d) (n p : ℕ) :
    (x * geomR d n).testBit p = (decide (p < d * n) && x.testBit (p % d)) := by
  induction n generalizing p with
  | zero => simp [geomR]
  | succ n ih =>
    rw [geomR, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.add_comm,
      Nat.testBit_two_pow_mul_add _ hx]
    by_cases hp : p < d
    · rw [ite_eq_left hp, Nat.mod_eq_of_lt hp, decide_eq_true (show p < d * (n + 1) by
        rw [Nat.mul_succ]; omega), Bool.true_and]
    · rw [ite_eq_right hp, ih]
      have e : (p - d) % d = p % d := by
        conv => rhs; rw [show p = p - d + d by omega]
        rw [Nat.add_mod_right]
      rw [e]
      congr 1
      exact decide_eq_decide.mpr (by rw [Nat.mul_succ]; omega)

theorem testBit_low_ones (r : ℕ) : (18446744073709551615 : ℕ).testBit r = decide (r < 64) := by
  rw [show (18446744073709551615 : ℕ) = 2 ^ 64 - 1 by norm_num, Nat.testBit_two_pow_sub_one]

/-- Word `B` of `x` lands at bit `7680*B`. -/
theorem spread_testBit {nb x : ℕ} (hnb : nb ≤ 64) (hx : x < 2 ^ 7616) (p : ℕ) :
    (spread nb x).testBit p =
      (decide (p % 7680 < 64 ∧ p / 7680 < nb) && x.testBit (64 * (p / 7680) + p % 7680)) := by
  unfold spread
  rw [land_eq, mul_eq', mul_eq', geom_eq (by decide), geom_eq (by decide), Nat.testBit_and,
    rep_testBit hx, rep_testBit (by norm_num), testBit_low_ones]
  by_cases h : p % 7680 < 64 ∧ p / 7680 < nb
  · have h1 : p < 7616 * nb := by omega
    have h2 : p % 7616 = 64 * (p / 7680) + p % 7680 := by omega
    have h3 : p < 7680 * nb := by omega
    simp only [h, h1, h2, h3, decide_true, Bool.true_and, Bool.and_true, and_self]
  · rw [decide_eq_false h, Bool.false_and]
    by_cases h4 : p % 7680 < 64
    · rw [decide_eq_false (show ¬p < 7680 * nb by omega), Bool.false_and, Bool.and_false]
    · rw [decide_eq_false h4, Bool.and_false, Bool.and_false]

theorem spread_low {nb x p : ℕ} (hnb : nb ≤ 64) (hx : x < 2 ^ 7616)
    (h : (spread nb x).testBit p = true) : p % 7680 < 64 := by
  rw [spread_testBit hnb hx] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-! ## Relative orders side by side -/

theorem lanesUpTo_testBit (g : ℕ → ℕ) (n p : ℕ) :
    (lanesUpTo g n).testBit p = true ↔ ∃ f < n, 64 * f ≤ p ∧ (g f).testBit (p - 64 * f) = true := by
  induction n with
  | zero => simp [lanesUpTo]
  | succ n ih =>
    change (Nat.lor (lanesUpTo g n) (Nat.shiftLeft (g n) (Nat.mul 64 n))).testBit p = true ↔ _
    rw [lor_eq, shiftLeft_eq', mul_eq', Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft]
    constructor
    · rintro (⟨f, hf, h1, h2⟩ | h)
      · exact ⟨f, by omega, h1, h2⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨n, by omega, h.1, h.2⟩
    · rintro ⟨f, hf, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
      · exact .inl ⟨f, hf, h1, h2⟩
      · right
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1, h2⟩

/-- When every piece lives in the first word of each block, slot `64*e+r` of
block `B` reads piece `e`. -/
theorem lanesFrom_testBit {g : ℕ → ℕ} (hg : ∀ f p, (g f).testBit p = true → p % 7680 < 64)
    {B e r : ℕ} (he : e < 120) (hr : r < 64) :
    (lanesFrom g).testBit (7680 * B + 64 * e + r) = (g e).testBit (7680 * B + r) := by
  apply Bool.eq_iff_iff.mpr
  unfold lanesFrom
  rw [lanesUpTo_testBit]
  constructor
  · rintro ⟨f, hf, h1, h2⟩
    have low := hg f _ h2
    have fe : f = e := by omega
    subst fe
    rwa [show 7680 * B + 64 * f + r - 64 * f = 7680 * B + r by omega] at h2
  · intro h
    exact ⟨e, he, by omega, by rwa [show 7680 * B + 64 * e + r - 64 * e = 7680 * B + r by omega]⟩

theorem slot_eq (p : ℕ) : p = 7680 * (p / 7680) + 64 * (p % 7680 / 64) + p % 64 := by omega

/-! ## Windows and right operands -/

theorem win_testBit (b0 nb x s : ℕ) :
    (win b0 nb x).testBit s = (decide (s < 7680 * nb) && x.testBit (7680 * b0 + s)) := by
  unfold win
  rw [bool_rec_eq]
  split
  · rw [shiftRight_eq', mod_eq', pow_eq', mul_eq', mul_eq', add_eq', Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow]
    by_cases h : s < 7680 * nb
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  · rw [shiftRight_eq', mod_eq', pow_eq', mul_eq', mul_eq', Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]

theorem win_lt (b0 nb x : ℕ) : win b0 nb x < 2 ^ (7680 * nb) := by
  apply Nat.lt_pow_two_of_testBit
  intro s hs
  rw [win_testBit, decide_eq_false (by omega), Bool.false_and]

theorem range_testBit (lo hi u : ℕ) :
    (2 ^ hi - 2 ^ lo).testBit u = decide (lo ≤ u ∧ u < hi) := by
  by_cases h : lo ≤ hi
  · have e : 2 ^ hi - 2 ^ lo = (2 ^ (hi - lo) - 1) <<< lo := by
      rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel h]
    rw [e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hu : lo ≤ u
    · simp only [ge_iff_le, hu, decide_true, Bool.true_and, true_and]
      exact decide_eq_decide.mpr (by omega)
    · simp only [ge_iff_le, hu, decide_false, Bool.false_and, false_and]
  · rw [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (by norm_num) (by omega)), Nat.zero_testBit]
    exact (decide_eq_false (by omega)).symm

/-- Slot `p` of the window stands for right operand `64*(b0+p/7680) + p%64`. -/
theorem rel_testBit {b0 nb : ℕ} (lo hi : ℕ) (hnb : nb ≤ 64) (p : ℕ) :
    (rel b0 nb lo hi).testBit p = decide (p / 7680 < nb ∧
      lo ≤ 64 * (b0 + p / 7680) + p % 64 ∧ 64 * (b0 + p / 7680) + p % 64 < hi) := by
  have small : ∀ y : ℕ, y % 2 ^ (64 * nb) < 2 ^ 7616 := fun y =>
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  unfold rel
  simp only [mod_eq', pow_eq', mul_eq', shiftRight_eq', sub_eq']
  conv_lhs => rw [slot_eq p]
  rw [lanesFrom_testBit (fun f p h => spread_low hnb (small _) h) (by omega) (by omega),
    spread_testBit hnb (small _), Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, range_testBit]
  have e1 : (7680 * (p / 7680) + p % 64) % 7680 = p % 64 := by omega
  have e2 : (7680 * (p / 7680) + p % 64) / 7680 = p / 7680 := by omega
  rw [e1, e2]
  by_cases h : p / 7680 < nb
  · rw [decide_eq_true (show p % 64 < 64 ∧ p / 7680 < nb from ⟨by omega, h⟩),
      decide_eq_true (show 64 * (p / 7680) + p % 64 < 64 * nb by omega), Bool.true_and,
      Bool.true_and, show 64 * b0 + (64 * (p / 7680) + p % 64) = 64 * (b0 + p / 7680) + p % 64 by ring]
    exact decide_eq_decide.mpr (by simp [h])
  · rw [decide_eq_false (show ¬(p % 64 < 64 ∧ p / 7680 < nb) by omega), Bool.false_and]
    exact (decide_eq_false (by omega)).symm

/-! ## Translations -/

/-- The translation keys up to position `n`. -/
noncomputable def keysUpTo (x n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) []
    (fun i ih => Bool.rec (motive := fun _ => List ℕ) ih
      (Nat.add (Nat.mul 16 (Nat.mod i 16)) (Nat.div i 16) :: ih)
      (Nat.beq (Nat.mod (Nat.shiftRight x i) 2) 1)) n

theorem keys_eq (x : ℕ) : keys x = keysUpTo x 256 := rfl

theorem bit_beq (x i : ℕ) : Nat.beq (Nat.mod (Nat.shiftRight x i) 2) 1 = x.testBit i := by
  rw [beq_eq', mod_eq', shiftRight_eq', Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]

theorem mem_keysUpTo {x n k : ℕ} :
    k ∈ keysUpTo x n ↔ ∃ i < n, x.testBit i = true ∧ k = 16 * (i % 16) + i / 16 := by
  induction n with
  | zero => simp [keysUpTo]
  | succ n ih =>
    change k ∈ Bool.rec (motive := fun _ => List ℕ) (keysUpTo x n)
      (Nat.add (Nat.mul 16 (Nat.mod n 16)) (Nat.div n 16) :: keysUpTo x n)
      (Nat.beq (Nat.mod (Nat.shiftRight x n) 2) 1) ↔ _
    rw [bit_beq, bool_rec_eq, add_eq', mul_eq', mod_eq', div_eq']
    constructor
    · intro h
      split at h
      · rcases List.mem_cons.mp h with h | h
        · exact ⟨n, by omega, by assumption, h⟩
        · obtain ⟨i, hi, h1, h2⟩ := ih.mp h
          exact ⟨i, by omega, h1, h2⟩
      · obtain ⟨i, hi, h1, h2⟩ := ih.mp h
        exact ⟨i, by omega, h1, h2⟩
    · rintro ⟨i, hi, h1, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · have := ih.mpr ⟨i, hi, h1, rfl⟩
        split
        · exact List.mem_cons_of_mem _ this
        · exact this
      · rw [ite_eq_left h1]
        exact List.mem_cons_self ..

theorem mem_keys {x k : ℕ} :
    k ∈ keys x ↔ ∃ i < 256, x.testBit i = true ∧ k = 16 * (i % 16) + i / 16 := by
  rw [keys_eq]
  exact mem_keysUpTo

theorem key_lt {i : ℕ} (h : i < 256) : 16 * (i % 16) + i / 16 < 256 := by omega

end MarkedTreeCut.FivePalette.Register.Tail
