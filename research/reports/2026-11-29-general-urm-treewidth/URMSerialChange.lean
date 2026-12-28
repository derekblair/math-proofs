import URMSerialBank
import URMHeadTotal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {n m : ℕ}

/-- Ordered input ports. The restored scratch is itself the new
bank. There is no second write after the return pass. -/
def streamBank (b : Bank n m) (q d : Bus m) : BankOut :=
  let x := emit [] (frames (socketLayout n) b)
  let y := emit [] (List.ofFn q)
  let z := emit [] (List.ofFn d)
  let u := changeBank n x.1 y.1 z.1
  { u with work := 2*x.2+2*y.2+2*z.2+u.work }

def bankExtra (n m : ℕ) := 10*bankSize n m+8*m+2

theorem streamBank_eq (b : Bank n m) (q d : Bus m) :
    streamBank b q d =
      ⟨frames (socketLayout n) (condition b q d).value,[],(condition b q d).gates,
        2*bankSize n m+bankExtra n m⟩ := by
  have h := changeBank_eq b q d []
  rw [List.append_nil] at h
  simp only [streamBank,emit_spec,List.append_nil,List.length_ofFn,frames_length,h,
    bankExtra,bankSize,sendFee,condition]
  congr 1 <;> ring

theorem bank_extra_le (n m r : ℕ) :
    bankExtra n m ≤ 2*HeadTape.probeFee n m r := by
  have room : m ≤ bankSize n m :=
    le_mul_of_one_le_right (Nat.zero_le _) (by omega : 1 ≤ 2+(n+1))
  have pos : 1 ≤ HeadTape.evalFee n m r := by
    unfold HeadTape.evalFee pinBits cellBits
    omega
  unfold bankExtra HeadTape.probeFee
  omega

theorem all_banks_le (n g : ℕ) (s : Dense.Streams m) :
    m*bankExtra n m ≤ 2*HeadTape.surcharge n g s := by
  have h := Nat.mul_le_mul_left m (bank_extra_le n m s.steps)
  rw [← mul_assoc,mul_comm m 2,mul_assoc] at h
  unfold HeadTape.surcharge HeadTape.charge HeadTape.walkFee
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.streamBank_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.bank_extra_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.all_banks_le
