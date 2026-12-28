import MathProofs.Erdos151.RamseyRestorationGain

/-! Integer multipliers for the 126-edge deletion and coverage bounds.
Each row gives a degree price and nonnegative multipliers for the
neighbor deficit, the marks seen, and the number of blank neighbors.
All comparisons are local to a vertex or the ends of a single edge. -/
noncomputable section
namespace Erdos151.MarkSums.LocalPrices

structure Prices where
  degree : ℕ
  deficit : ℕ
  marks : ℕ
  blanks : ℕ

def prices : ℕ → ℕ → Prices
  | 0, 5 => ⟨620, 0, 0, 0⟩
  | 0, 6 => ⟨442, 0, 0, 0⟩
  | 0, 7 => ⟨104, 5, 0, 160⟩
  | 0, 8 => ⟨24, 178, 24, 62⟩
  | 1, 5 => ⟨312, 19, 0, 222⟩
  | 1, 6 => ⟨208, 80, 0, 148⟩
  | 1, 7 => ⟨147, 104, 43, 31⟩
  | 1, 8 => ⟨0, 104, 0, 0⟩
  | 2, 5 => ⟨386, 100, 0, 0⟩
  | 2, 6 => ⟨208, 61, 0, 0⟩
  | 2, 7 => ⟨104, 18, 0, 0⟩
  | 3, 5 => ⟨319, 0, 0, 0⟩
  | 3, 6 => ⟨276, 0, 0, 0⟩
  | 4, 5 => ⟨491, 0, 0, 0⟩
  | _, _ => ⟨0, 0, 0, 0⟩

def need (d : ℕ) := 11 - d + (if d = 5 then 1 else 0)

def demand (i d j k : ℕ) :=
  (prices i d).deficit * (8-k) + (prices i d).marks * j

def allowance (i d j : ℕ) :=
  (prices i d).degree + (prices i d).blanks * zeroWt j

def three (i : ℕ) := if i = 3 then 1 else 0

theorem vertex_table : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    d * (prices i d).degree + (prices i d).blanks * 3 + 287*d +
        312*(if i = 1 then 1 else 0) ≤
      (prices i d).deficit * need d + (prices i d).marks * (6-i) +
        172*gain i d + 1927 + 69*zeroWt i + 369*i := by decide +kernel

set_option maxHeartbeats 800000 in
theorem edge_table : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    ∀ j ≤ 4, ∀ k ≤ 8, 5 ≤ k → k+j ≤ 9 → i+j ≤ 6 →
    172 * (copies (i+j) + charge i + charge j) + demand i d j k + demand j k i d ≤
      172 * 14 + allowance i d j + allowance j k i + 136 * (three i * three j) := by
  decide +kernel

end Erdos151.MarkSums.LocalPrices
