import MathProofs.DyadicRank.TaggedBlock
import Mathlib.Tactic.Ring

/-! The two key formats of Sections 581–582 fit below the square of the
order. Directed occurrences use n·x + y in permutation positions and
batch hits use j·a + i for target j and candidate i. Equal quotients by
the candidate count name one active column. -/
namespace DyadicRank.StoredBit

theorem pair_key_lt {n x y : ℕ} (hx : x < n) (hy : y < n) : n * x + y < n * n := by
  have h1 : n * x + y < n * x + n := Nat.add_lt_add_left hy (n * x)
  have h2 : n * x + n = n * (x + 1) := by ring
  have h3 : n * (x + 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
  rw [h2] at h1
  exact lt_of_lt_of_le h1 h3

theorem hit_key_lt {n a i j : ℕ} (ha : a ≤ n) (hj : j < n) (hi : i < a) : j * a + i < n * n := by
  have h1 : j * a + i < j * a + a := Nat.add_lt_add_left hi (j * a)
  have h2 : j * a + a = (j + 1) * a := by ring
  have h3 : (j + 1) * a ≤ n * a := Nat.mul_le_mul_right a (by omega)
  have h4 : n * a ≤ n * n := Nat.mul_le_mul_left n ha
  rw [h2] at h1
  exact lt_of_lt_of_le h1 (h3.trans h4)

theorem hit_key_div {a i j : ℕ} (ha : 0 < a) (hi : i < a) : (j * a + i) / a = j := by
  have h : (i + a * j) / a = i / a + j := Nat.add_mul_div_left i j ha
  rw [Nat.div_eq_of_lt hi, Nat.zero_add] at h
  calc (j * a + i) / a = (i + a * j) / a := by ring
    _ = j := h

theorem hit_key_mod {a i j : ℕ} (hi : i < a) : (j * a + i) % a = i := by
  have h : (i + j * a) % a = i % a := Nat.add_mul_mod_self_right i j a
  rw [Nat.mod_eq_of_lt hi] at h
  calc (j * a + i) % a = (i + j * a) % a := by ring
    _ = i := h

/-- Equal quotients by the candidate count give the same column. -/
theorem same_column {a i i' j j' : ℕ} (ha : 0 < a) (hi : i < a) (hi' : i' < a)
    (h : (j * a + i) / a = (j' * a + i') / a) : j = j' := by
  rw [hit_key_div ha hi, hit_key_div ha hi'] at h
  exact h

end DyadicRank.StoredBit
