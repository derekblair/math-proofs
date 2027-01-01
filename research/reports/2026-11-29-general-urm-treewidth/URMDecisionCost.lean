import URMDecisionSession

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

variable {m : ℕ}

/-- One evaluation pays for the fixed and linear terms. The m
probes pay for the quadratic part, even with no instructions. -/
theorem decision_le (n r : ℕ) (a : Question m) :
    decisionCost a ≤ reserve n m r+m*probeReserve n m r := by
  have w : cellBits n m ≤ writeCost n m r :=
    le_mul_of_one_le_left (Nat.zero_le _) (by omega : 1 ≤ r+1)
  have c := cell_ge n m
  have sq : m ≤ m*m := by
    cases m with
    | zero => exact le_rfl
    | succ j => rw [Nat.succ_mul]; omega
  have h : 192*m ≤ probeReserve n m r := by
    unfold probeReserve reserve
    omega
  have g := Nat.mul_le_mul_left m h
  rw [mul_left_comm m 192] at g
  have fixed : 64*(m*m)+112*m+16 ≤ reserve n m r := by
    unfold reserve
    omega
  cases a <;> simp only [decisionCost,downPrice,upPrice,mul_assoc] <;> omega

theorem quote_le (B n g : ℕ) (x : Dense.Streams m) (a : Question m) :
    quoteWork g x a ≤ Ribbon.price B n g x := by
  have h := decision_le n x.steps a
  unfold quoteWork Ribbon.price
  split <;> omega

structure Account where
  receipt : Receipt
  files : Bill
  decisions : ℕ

def Account.total (z : Account) := z.files.total+z.decisions

def within (z : Account) (p : ℕ) := covered z.files p ∧ z.decisions ≤ p

theorem total_le (z : Account) (p extra : ℕ) (h : within z p) (g : extra ≤ 9*p) :
    z.total+extra ≤ 19*p := by
  obtain ⟨⟨a,b⟩,d⟩ := h
  unfold Account.total Bill.total
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.decision_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.quote_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.total_le
