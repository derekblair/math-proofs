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

def words (n e : ℕ) := 3 * n + 2 * e + 2

theorem fit (n e : ℕ) : words n e ≤ 2 + 3 * n + 3 * e := by
  unfold words
  omega

theorem within (n e : ℕ) (b : Block) : start n e b + length n e b ≤ words n e := by
  cases b <;> unfold start length words <;> omega

theorem disjoint (n e : ℕ) (b b' : Block) : b ≠ b' →
    start n e b + length n e b ≤ start n e b' ∨ start n e b' + length n e b' ≤ start n e b := by
  cases b <;> cases b' <;> intro _h <;> try exact (_h rfl).elim <;>
    unfold start length <;> omega

/-- Two sorted copies of the raw keys fit in the prefix when one is the
later target array. -/
def sortWords (n e : ℕ) := 2 * n + 2 * e

theorem sort_fit (n e : ℕ) : sortWords n e ≤ words n e := by
  unfold sortWords words
  omega

end DyadicRank.StoredBit
