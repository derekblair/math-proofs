import MathProofs.DyadicRank.TaggedBlock

/-! The two key formats of Sections 581–582 fit below the square of the
order. Directed occurrences use n·x + y in permutation positions and
batch hits use j·a + i for target j and candidate i. Equal quotients by
the candidate count name one active column. -/
namespace DyadicRank.StoredBit

theorem pair_key_lt {n x y : ℕ} (hn : 0 < n) (hx : x < n) (hy : y < n) : n * x + y < n * n := by
  have h1 : n * x ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
  rw [Nat.mul_sub, Nat.mul_one] at h1
  omega

theorem hit_key_lt {n a i j : ℕ} (ha : a ≤ n) (hj : j < n) (hi : i < a) : j * a + i < n * n := by
  have h1 : j * a < n * a := Nat.mul_lt_mul_of_pos_right hj (by omega)
  have h2 : n * a ≤ n * n := Nat.mul_le_mul_left n ha
  omega

theorem hit_key_div {a i j : ℕ} (ha : 0 < a) (hi : i < a) : (j * a + i) / a = j := by
  have h := Nat.add_mul_div_left i j ha
  rw [Nat.div_eq_of_lt hi, Nat.zero_add] at h
  calc (j * a + i) / a = (i + j * a) / a := by rw [Nat.add_comm]
    _ = j := h

theorem hit_key_mod {a i j : ℕ} (hi : i < a) : (j * a + i) % a = i := by
  have h := Nat.add_mul_mod_self_right i j a
  rw [Nat.mod_eq_of_lt hi] at h
  calc (j * a + i) % a = (i + j * a) % a := by rw [Nat.add_comm]
    _ = i := h

/-- Equal quotients by the candidate count give the same column. -/
theorem same_column {a i i' j j' : ℕ} (ha : 0 < a) (hi : i < a) (hi' : i' < a)
    (h : (j * a + i) / a = (j' * a + i') / a) : j = j' := by
  rw [hit_key_div ha hi, hit_key_div ha hi'] at h
  exact h

end DyadicRank.StoredBit
