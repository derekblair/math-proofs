import MathProofs.Erdos151.RamseyPriceBound

/-! At seven blanks, fourteen private vertices and forty incidences
there are only doubles besides the blanks and private vertices.
Two local comparisons bound the number of degree-seven doubles
from opposite directions. -/
noncomputable section
namespace Erdos151.MarkSums.SevenPrices

structure Rates where
  degree : ℕ
  deficit : ℕ
  marks : ℕ
  blanks : ℕ
  rounding : ℕ
  fives : ℕ

def rates : Bool → ℕ → ℕ → Rates
  | false, 0, 5 => ⟨111, 0, 0, 0, 0, 0⟩
  | false, 0, 6 => ⟨64, 0, 0, 0, 0, 0⟩
  | false, 0, 7 => ⟨47, 0, 22, 0, 0, 0⟩
  | false, 0, 8 => ⟨0, 17, 0, 0, 30, 0⟩
  | false, 1, 5 => ⟨111, 5, 0, 0, 0, 0⟩
  | false, 1, 6 => ⟨64, 0, 11, 0, 0, 0⟩
  | false, 1, 7 => ⟨17, 17, 0, 30, 0, 0⟩
  | false, 1, 8 => ⟨0, 17, 0, 0, 0, 0⟩
  | false, 2, 5 => ⟨81, 22, 0, 0, 0, 0⟩
  | false, 2, 6 => ⟨34, 2, 0, 0, 15, 0⟩
  | false, 2, 7 => ⟨17, 2, 0, 0, 0, 0⟩
  | true, 0, 5 => ⟨126, 0, 0, 0, 0, 0⟩
  | true, 0, 6 => ⟨84, 0, 0, 0, 0, 0⟩
  | true, 0, 7 => ⟨42, 0, 10, 0, 0, 0⟩
  | true, 0, 8 => ⟨0, 42, 0, 0, 0, 0⟩
  | true, 1, 5 => ⟨126, 26, 0, 0, 0, 0⟩
  | true, 1, 6 => ⟨84, 0, 45, 0, 0, 0⟩
  | true, 1, 7 => ⟨30, 18, 12, 12, 0, 0⟩
  | true, 1, 8 => ⟨0, 18, 0, 0, 0, 0⟩
  | true, 2, 5 => ⟨78, 29, 0, 0, 0, 33⟩
  | true, 2, 6 => ⟨36, 6, 0, 0, 0, 10⟩
  | true, 2, 7 => ⟨18, 0, 0, 0, 0, 0⟩
  | _, _, _ => ⟨0, 0, 0, 0, 0, 0⟩

def seven (i d : ℕ) := if i = 2 ∧ d = 7 then 1 else 0
def five (d : ℕ) := if d = 5 then 1 else 0

def demand (b : Bool) (i d j k : ℕ) :=
  (rates b i d).deficit * (8-k) + (rates b i d).marks * j +
    (rates b i d).rounding * rounded k

def allowance (b : Bool) (i d j k : ℕ) :=
  (rates b i d).degree + (rates b i d).blanks * zeroWt j +
    (rates b i d).fives * five k

def factor (b : Bool) : ℕ := if b then 48 else 30
def correction (b : Bool) : ℕ := if b then 12 else 0

theorem vertex_table : ∀ b : Bool, ∀ i ≤ 2, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    d * (rates b i d).degree + (rates b i d).blanks * 3 + (rates b i d).fives * 1 +
        (if b then 24 else 102)*d + (if b then 274 else 56)*zeroWt i +
        (if b then 202 else 0)*(if i = 1 then 1 else 0) +
        (if b then 46 else 0)*seven i d ≤
      (rates b i d).deficit * LocalPrices.need d + (rates b i d).marks * (6-i) +
        (rates b i d).rounding * needed d + factor b * gain i d +
        (if b then 340 else 761) + (if b then 0 else 4)*(if i = 1 then 1 else 0) +
        (if b then 0 else 64)*seven i d := by
  intro b
  cases b <;> decide +kernel

set_option maxHeartbeats 800000 in
theorem edge_table : ∀ b : Bool, ∀ i ≤ 2, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    ∀ j ≤ 2, ∀ k ≤ 8, 5 ≤ k → k+j ≤ 9 →
    factor b * (copies (i+j) + charge i + charge j) + demand b i d j k + demand b j k i d ≤
      factor b * 14 + allowance b i d j k + allowance b j k i d +
        factor b * (zeroWt i * zeroWt j) + correction b * (seven i d * seven j k) := by
  intro b
  cases b <;> decide +kernel

end Erdos151.MarkSums.SevenPrices
