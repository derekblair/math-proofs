import URMExtentSeed

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Routing

/-- After the initial pin allowance, a further instruction with
current pin length p adds two such pins, two control bits and
one extra position on the final pin. These count lengths only,
not the instruction boundaries in the original order. -/
def more : ℕ → ℕ → ℕ
  | _, 0 => 0
  | p, r+1 => 2*p+3+more (p+1) r

def extra : ℕ → ℕ → ℕ
  | _, 0 => 0
  | p, r+1 => 14*p+8+extra (p+1) r

theorem more_eq (p r : ℕ) : more p r = r*r+2*r+2*r*p := by
  induction r generalizing p with
  | zero => simp [more]
  | succ r ih => rw [more,ih]; ring

theorem size_eq (n m r : ℕ) :
    tapeBits n m r = first n m + more (first n m) r := by
  rw [tapeBits_eq,more_eq,first]
  ring

theorem extra_le (p r : ℕ) : extra p r ≤ 7*more p r := by
  induction r generalizing p with
  | zero => simp [extra,more]
  | succ r ih =>
    have h := ih (p+1)
    rw [extra,more]
    omega

theorem fits (p r : ℕ) : r ≤ more p r := by
  rw [more_eq]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.more_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.size_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.extra_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.fits
