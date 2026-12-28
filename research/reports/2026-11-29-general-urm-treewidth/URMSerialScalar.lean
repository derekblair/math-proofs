import URMSerialFilter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {n m : ℕ}

def outputWord (d : ℕ) (xs : List Bool) : Bus d × ℕ :=
  let z := pull d xs
  (z.value,2*z.reads)

theorem outputWord_eq {d : ℕ} (x : Bus d) :
    outputWord d (List.ofFn x) = (x,2*d) := by
  have h := pull_spec d x []
  rw [List.append_nil] at h
  rw [outputWord,h]

/-- Supply the two unchanged control words on every call. This
counts their delivery but assumes ordered ports for both words. -/
def countProbe (w : Bus (n+1)) (k : Bus (m+1)) (x : Cell n m) :
    Output (Bus (m+1)) × ℕ :=
  let a := emit [] (List.ofFn w)
  let b := emit [] (List.ofFn k)
  let c := supply x
  let z := filterCore a.1 b.1 c.1
  let t := outputWord (m+1) z.bits
  (⟨t.1,z.gates⟩,2*a.2+2*b.2+c.2+z.extra+t.2)

def scalarFee (n m : ℕ) :=
  2*(n+1)+2*(m+1)+2*cellBits n m+filterFee (n+1) (m+1)+2*(m+1)

theorem countProbe_eq (w : Bus (n+1)) (k : Bus (m+1)) (x : Cell n m) :
    countProbe w k x = (scalar w k x,scalarFee n m) := by
  simp only [countProbe,emit_spec,List.append_nil,List.length_ofFn,
    supply_eq,filterCore_eq,outputWord_eq,scalarFee] <;> rfl

theorem scalar_closed (n m : ℕ) :
    scalarFee n m = 70*(n+1)+14*(m+1)*(m+1)+48*(m+1)+24 := by
  rw [scalarFee,filterFee,tally_closed]
  unfold cellBits width compareFee passFee forkFee
  ring

theorem scalar_le (n m : ℕ) : scalarFee n m ≤ 13*scalarPrice n m := by
  have h : m+1 ≤ (m+1)*(m+1) :=
    le_mul_of_one_le_right (Nat.zero_le _) (Nat.succ_pos _)
  simp only [scalar_closed,scalarPrice,mul_assoc]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.outputWord_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.countProbe_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.scalar_closed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.scalar_le
