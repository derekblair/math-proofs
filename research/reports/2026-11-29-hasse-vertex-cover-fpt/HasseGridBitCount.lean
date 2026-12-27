import HasseGridBitPairs

/-! Five parallel additions reduce a packed block to base-2^32 digits.
The digit sum is then a single remainder. The two size tests make the
fallback exact even if the caller supplies the wrong number of fields. -/
namespace HasseCounting.Stack.Minor.ParallelBits
open HasseVertexCoverFPT
set_option maxHeartbeats 1600000

private theorem bit_fields (n x : ℕ) (fit : x < 2^n) : fields 1 n x = ones x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at fit
    simp [fields, show x = 0 by omega, ones, encodeCount]
  | succ n ih =>
    have bit : ones (x % 2) = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h|h
      · simp [h, ones, encodeCount]
      · rw [h, one_bit]
    rw [pow_succ] at fit
    rw [fields, pow_one, ih (x/2) (by omega), ← bit]
    exact (split_bits x 1).symm

private def reduce : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k+1, n, x => combine (2^k) n (reduce k (2*n) x)

private theorem reduce_spec (k n x : ℕ) (fit : x < 2^(2^k*n)) :
    fields (2^k) n (reduce k n x) = ones x ∧ reduce k n x < 2^(2^k*n) := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, reduce] at fit ⊢
    exact ⟨bit_fields n x fit, fit⟩
  | succ k ih =>
    rw [pow_succ, Nat.mul_assoc] at fit
    have prev := (ih (2*n) fit).1
    rw [reduce, pow_succ, Nat.mul_two]
    have pair := combine_fields (2^k) n (reduce k (2*n) x)
    exact ⟨pair.1.trans prev, pair.2⟩

private theorem residue (w n x : ℕ) (fit : x < 2^(w*n)) :
    x % (2^w-1) = fields w n x % (2^w-1) := by
  have base : 2^w % (2^w-1) = 1 % ((2:ℕ)^w-1) := by
    have pos := Nat.two_pow_pos w
    generalize (2:ℕ)^w = u at pos ⊢
    cases u with
    | zero => omega
    | succ u => rw [Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.add_comm, Nat.add_mod_right]
  induction n generalizing x with
  | zero =>
    simp only [mul_zero, pow_zero] at fit
    rw [show x = 0 by omega, fields]
  | succ n ih =>
    rw [Nat.mul_succ, pow_add] at fit
    have small : x / 2^w < 2^(w*n) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr fit
    calc
      _ = (x % 2^w + 2^w * (x / 2^w)) % (2^w-1) := by rw [Nat.mod_add_div]
      _ = _ := by
        rw [Nat.add_mod, Nat.mul_mod, base, ← Nat.mul_mod, one_mul, ih _ small,
          ← Nat.add_mod, fields]

def count (n x : ℕ) :=
  if 32*n < 2^32-1 ∧ x < 1 <<< (32*n) then reduce 5 n x % (2^32-1)
  else ones x

theorem count_eq (n x : ℕ) : count n x = ones x := by
  rw [count, Nat.shiftLeft_eq, one_mul]
  split
  · rename_i h
    obtain ⟨eq,fit⟩ := reduce_spec 5 n x h.2
    change fields 32 n (reduce 5 n x) = ones x at eq
    rw [residue 32 n _ fit, eq, Nat.mod_eq_of_lt ((Affine.ones_upper h.2).trans_lt h.1)]
  · rfl

end HasseCounting.Stack.Minor.ParallelBits
