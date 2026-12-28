import URMSerialRound

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open HeadTape
variable {d r : ℕ}

theorem sweepDigits_eq (x : Bus d) (y : Bus r) (p : ℕ) :
    sweepDigits (List.ofFn y).reverse ⟨List.ofFn x,List.ofFn (zero d),0,p⟩ =
      ⟨List.ofFn x,List.ofFn (multiply d x r y).value,11*d*r,p+r*digitFee d⟩ := by
  induction r with
  | zero => simp only [List.ofFn_zero,List.reverse_nil,sweepDigits,multiply,
      mul_zero,zero_mul,add_zero]
  | succ r ih =>
    rw [List.ofFn_succ,List.reverse_cons,sweep_last,ih,update_eq]
    simp only [multiply,digitStep,Nat.mul_succ,Nat.succ_mul,add_assoc]

/-- First reverse the multiplier. Generate an accumulator of zeros
from the multiplicand. Consume all multiplier bits high first and
release the saved multiplicand after the last test. -/
def timesWord (xs ys : List Bool) : Mixed :=
  let a := restore ys [] 0
  let z := fork (fun _ _ => false) xs
  let u := sweepDigits a.1 ⟨z.kept,z.made,0,a.2+z.extra⟩
  ⟨u.data,u.gates,dropWord u.base (u.extra+1)⟩

def timesFee (d r : ℕ) := 5*r+1+forkFee d+r*digitFee d+1+3*d+1

theorem times_eq (x : Bus d) (y : Bus r) :
    timesWord (List.ofFn x) (List.ofFn y) =
      ⟨List.ofFn (multiply d x r y).value,11*d*r,timesFee d r⟩ := by
  simp only [timesWord,restore_eq,List.append_nil,List.length_ofFn,zero_fork,
    sweepDigits_eq,dropWord_eq,zero_add,timesFee]

theorem times_closed (d r : ℕ) :
    timesFee d r = 60*d*r+21*d+18*r+6 := by
  unfold timesFee digitFee forkFee passFee
  ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.sweepDigits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.times_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.times_closed
