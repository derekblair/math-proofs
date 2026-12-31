import MathProofs.DyadicRank.TaggedBlock

/-! Live frames of the descent of Section 583. An interval of size
below two is a leaf. Otherwise both halves are visited in turn, so the
live frames are one plus the larger of the two children. Intervals of
size at most 2^L need at most L frames below the root. -/
namespace DyadicRank.StoredBit

def frames : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | L + 1, lo, hi =>
    if hi - lo < 2 then 0
    else 1 + max (frames L lo ((lo + hi) / 2)) (frames L ((lo + hi) / 2) hi)

theorem frames_le (L : ℕ) : ∀ lo hi : ℕ, hi - lo ≤ 2 ^ L → frames L lo hi ≤ L := by
  induction L with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ L ih =>
    intro lo hi h
    rw [Nat.pow_succ] at h
    rw [frames]
    split
    · exact Nat.zero_le _
    · have h1 : (lo + hi) / 2 - lo ≤ 2 ^ L := by omega
      have h2 : hi - (lo + hi) / 2 ≤ 2 ^ L := by omega
      have d1 := ih lo ((lo + hi) / 2) h1
      have d2 := ih ((lo + hi) / 2) hi h2
      have : max (frames L lo ((lo + hi) / 2)) (frames L ((lo + hi) / 2) hi) ≤ L :=
        max_le d1 d2
      omega

/-- Every interval of the dyadic split of 0..n has size at most n. -/
theorem root_frames (L n : ℕ) (h : n ≤ 2 ^ L) : frames L 0 n ≤ L :=
  frames_le L 0 n (by simpa using h)

/-- An interval has one side of at most half its size, rounded up. -/
theorem half_le (lo hi : ℕ) : (lo + hi) / 2 - lo ≤ (hi - lo + 1) / 2 ∧
    hi - (lo + hi) / 2 ≤ (hi - lo + 1) / 2 + 1 := by
  omega

end DyadicRank.StoredBit
