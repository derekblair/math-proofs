import URMOperandRun
import URMJobTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
open OperandTape Returns Linker Sequential
variable {w h n m : ℕ}

/-- Both projections share each step and each gather. Only the
state projection supplies the next transition. -/
def sample (b : ℕ) : ℕ → Device w h n m → Device w h n m × ℕ
  | 0, z => (z,0)
  | i+1, z =>
    let a := meteredStep b z
    let r := sample b i a.1
    (r.1,a.2+r.2)

theorem sample_state (b i : ℕ) (z : Device w h n m) :
    (sample b i z).1 = march b i z := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih => exact ih (advanceTape b z)

def fee (b i : ℕ) (z : Device w h n m) := (sample b i z).2

theorem fee_one (b : ℕ) (z : Device w h n m) : fee b 1 z = (meteredStep b z).2 := by
  simp only [fee,sample,add_zero]

theorem fee_succ (b i : ℕ) (z : Device w h n m) :
    fee b (i+1) z = (meteredStep b z).2 + fee b i (advanceTape b z) := rfl

theorem fee_add (b i j : ℕ) (z : Device w h n m) :
    fee b (i+j) z = fee b i z + fee b j (march b i z) := by
  induction i generalizing z with
  | zero => simp only [zero_add,fee,sample,march]
  | succ i ih => rw [Nat.succ_add,fee_succ,ih,fee_succ,march,add_assoc]

theorem fee_done (b j : ℕ) (out : Tally (Readout (Output (Pool w h n m))))
    (l r : List Bool) (saved : Saved) (extra : ℕ) (f : List Bool) :
    fee b j (.done out l r saved extra,f) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [fee_succ,advanceTape,meteredStep,step,ih,zero_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.sample_state
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.fee_one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.fee_succ
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.fee_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.fee_done
