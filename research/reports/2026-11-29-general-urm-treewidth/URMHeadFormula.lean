import URMHeadBudget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing

def perRow (n m d : ℕ) := 7*d+5+(18*cellBits n m+4)
def offers (m r : ℕ) := (3*r+1)*m + r*r

theorem sweepFee_eq (n m d k : ℕ) :
    sweepFee n m d k = k*perRow n m d := by
  unfold sweepFee perRow
  ring

/-- Include just the register part of the final pin. This gives
the square directly, without an arithmetic sum or subtraction. -/
theorem prefix_square (n m r : ℕ) :
    prefixFee n m r + r*perRow n m (cellBits n m) =
      7*codeBits n m r + 3*r*sockets n m + r*r*perRow n m (cellBits n m) +
        2*r*(18*cellBits n m+4) + r*cellBits n m := by
  induction r with
  | zero => simp [prefixFee,codeBits]
  | succ j ih =>
    rw [prefixFee,codeBits]
    calc
      _ = (prefixFee n m j + j*perRow n m (cellBits n m)) +
          stepFee n m j + perRow n m (cellBits n m) := by ring
      _ = _ := by
        rw [ih]
        simp only [stepFee,blockFee,pinFee,sweepFee_eq]
        ring

theorem eval_closed (n m r : ℕ) :
    evalFee n m r = 7*readCost n m r + writeCost n m r + 2*(r*cellBits n m) +
      5*offers m r + (offers m r+2*r)*(18*cellBits n m+4) := by
  calc
    _ = (prefixFee n m r + r*perRow n m (cellBits n m)) + 7*pinBits n m r +
        sockets n m + cellBits n m + 2*(r*cellBits n m) := by
      rw [evalFee,pinFee,sweepFee_eq]
      ring
    _ = _ := by
      rw [prefix_square]
      simp only [sockets,sweepFee_eq,perRow,readCost,writeCost,bankSize,tapeBits,offers]
      ring

theorem charge_closed (n m r len : ℕ) :
    charge n m r len =
      (len+1)*(evalFee n m r + (r+2)) + 10*len*bankSize n m := by
  unfold charge walkFee probeFee control
  ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.sweepFee_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.prefix_square
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.eval_closed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.charge_closed
