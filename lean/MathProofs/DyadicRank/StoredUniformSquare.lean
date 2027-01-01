import MathProofs.DyadicRank.StoredFastTile

/-! Fresh six-word reverse records, interleaved with arrays of addresses.
A linear record computes x + c*y. A product record computes x*y.
The square keeps even the zero terms. No release credit is used. -/
namespace DyadicRank.StoredUniform

def gates : ℕ → ℕ
  | 0 => 1
  | m+1 => 48*gates m + 2304*16^m

def pointers : ℕ → ℕ
  | 0 => 1
  | m+1 => 48*pointers m + 112*16^m

def words (m : ℕ) := 6*gates m + pointers m

theorem gates_exact (m : ℕ) : gates m + 72*16^m = 73*48^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [gates, pow_succ (16:ℕ), pow_succ (48:ℕ)]
    omega

theorem pointers_exact (m : ℕ) : 2*pointers m + 7*16^m = 9*48^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pointers, pow_succ (16:ℕ), pow_succ (48:ℕ)]
    omega

/-- Two padded input arrays and a possible accumulator update at
every padded output are included outside the square recursion. -/
theorem tile_words (m : ℕ) : words m + 8*16^m ≤ 443*48^m := by
  have hg := gates_exact m
  have hp := pointers_exact m
  unfold words
  omega

end DyadicRank.StoredUniform
