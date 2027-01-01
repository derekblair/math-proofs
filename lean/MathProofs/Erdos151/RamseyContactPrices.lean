import MathProofs.Erdos151.RamseyLocalPrices

/-! A second set of multipliers for the deletion floor at 126 edges.
The bill includes 116 per mark seen from a blank. This lets the
private group bound contribute even when the local coverage price
at that blank is zero. -/
noncomputable section
namespace Erdos151.MarkSums.ContactPrices

def prices : ℕ → ℕ → LocalPrices.Prices
  | 0, 5 => ⟨900, 0, 0, 0⟩
  | 0, 6 => ⟨640, 0, 0, 0⟩
  | 0, 7 => ⟨367, 50, 0, 0⟩
  | 0, 8 => ⟨116, 251, 0, 0⟩
  | 1, 5 => ⟨579, 25, 0, 174⟩
  | 1, 6 => ⟨562, 281, 0, 0⟩
  | 1, 7 => ⟨251, 193, 58, 0⟩
  | 1, 8 => ⟨0, 193, 0, 0⟩
  | 2, 5 => ⟨612, 165, 0, 25⟩
  | 2, 6 => ⟨386, 125, 0, 0⟩
  | 2, 7 => ⟨193, 59, 0, 0⟩
  | 3, 5 => ⟨579, 63, 0, 0⟩
  | 3, 6 => ⟨390, 0, 0, 0⟩
  | 4, 5 => ⟨806, 0, 0, 0⟩
  | _, _ => ⟨0, 0, 0, 0⟩

def demand (i d j k : ℕ) :=
  (prices i d).deficit * (8-k) + (prices i d).marks * j + 116 * (zeroWt i * j)

def allowance (i d j : ℕ) :=
  (prices i d).degree + (prices i d).blanks * zeroWt j

theorem vertex_table : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    d * (prices i d).degree + (prices i d).blanks * 3 + 578*d +
        929*(if i = 1 then 1 else 0) ≤
      (prices i d).deficit * LocalPrices.need d + (prices i d).marks * (6-i) +
        232*gain i d + 4791 + 10*zeroWt i + 185*i := by decide +kernel

set_option maxHeartbeats 800000 in
theorem edge_table : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    ∀ j ≤ 4, ∀ k ≤ 8, 5 ≤ k → k+j ≤ 9 → i+j ≤ 6 →
    232 * (copies (i+j) + charge i + charge j) + demand i d j k + demand j k i d ≤
      232 * 14 + allowance i d j + allowance j k i +
        148 * (LocalPrices.three i * LocalPrices.three j) := by
  decide +kernel

end Erdos151.MarkSums.ContactPrices
