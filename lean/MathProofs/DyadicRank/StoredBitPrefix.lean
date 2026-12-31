import MathProofs.DyadicRank.TaggedBlock

/-! Layout of the persistent prefix of Section 581: the permutation,
its inverse, the raw keys, the compacted targets, the row boundaries
and the null cell. The cursor is a register. -/
namespace DyadicRank.StoredBit

inductive Block where
  | perm
  | inv
  | keys
  | targets
  | bounds
  | null

def start (n e : ℕ) : Block → ℕ
  | .perm => 0
  | .inv => n
  | .keys => 2 * n
  | .targets => 2 * n + e
  | .bounds => 2 * n + 2 * e
  | .null => 3 * n + 2 * e + 1

def length (n e : ℕ) : Block → ℕ
  | .perm => n
  | .inv => n
  | .keys => e
  | .targets => e
  | .bounds => n + 1
  | .null => 1

theorem start_perm (n e : ℕ) : start n e .perm = 0 := rfl
theorem start_inv (n e : ℕ) : start n e .inv = n := rfl
theorem start_keys (n e : ℕ) : start n e .keys = 2 * n := rfl
theorem start_targets (n e : ℕ) : start n e .targets = 2 * n + e := rfl
theorem start_bounds (n e : ℕ) : start n e .bounds = 2 * n + 2 * e := rfl
theorem start_null (n e : ℕ) : start n e .null = 3 * n + 2 * e + 1 := rfl
theorem length_perm (n e : ℕ) : length n e .perm = n := rfl
theorem length_inv (n e : ℕ) : length n e .inv = n := rfl
theorem length_keys (n e : ℕ) : length n e .keys = e := rfl
theorem length_targets (n e : ℕ) : length n e .targets = e := rfl
theorem length_bounds (n e : ℕ) : length n e .bounds = n + 1 := rfl
theorem length_null (n e : ℕ) : length n e .null = 1 := rfl

def words (n e : ℕ) := 3 * n + 2 * e + 2

theorem fit (n e : ℕ) : words n e ≤ 2 + 3 * n + 3 * e := by
  unfold words
  omega

theorem within (n e : ℕ) (b : Block) : start n e b + length n e b ≤ words n e := by
  cases b <;> unfold words <;> simp only [start_perm, start_inv, start_keys, start_targets,
    start_bounds, start_null, length_perm, length_inv, length_keys, length_targets,
    length_bounds, length_null] <;> omega

theorem disjoint (n e : ℕ) (b b' : Block) : b ≠ b' →
    start n e b + length n e b ≤ start n e b' ∨ start n e b' + length n e b' ≤ start n e b := by
  cases b <;> cases b' <;> intro _h <;>
    first
    | exact absurd rfl _h
    | simp only [start_perm, start_inv, start_keys, start_targets, start_bounds, start_null,
        length_perm, length_inv, length_keys, length_targets, length_bounds, length_null] <;>
        omega

/-- Two sorted copies of the raw keys fit in the prefix when one is the
later target array. -/
def sortWords (n e : ℕ) := 2 * n + 2 * e

theorem sort_fit (n e : ℕ) : sortWords n e ≤ words n e := by
  unfold sortWords words
  omega

end DyadicRank.StoredBit
