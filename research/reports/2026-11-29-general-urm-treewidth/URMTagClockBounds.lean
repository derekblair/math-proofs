import URMTagClockPeak
import URMTagClockLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
open Forest.TableTape Forest.Stream.Spool.Direct
open ReverseBank (width area)

/-- Keep the four adder tapes plus ten word slots. These allow
old and new versions of both counts and both endpoints, and a
pair buffer. The header word is on an already charged head. -/
def reserve (v : ℕ) := (6*v+2)+10*v

def resident (v n m g H : ℕ) :=
  H*(v+v)+2*(H*width n)+(v+v+width n)+2*area (v+v) n m g+reserve v

theorem trade (v n m g H : ℕ) :
    resident v n m g H+H*(v+v) = ReverseBank.room (v+v) n m g H+reserve v := by
  unfold resident ReverseBank.room
  omega

theorem high_le (v n m g H N E : ℕ) :
    high v N H (H*(v+v)) (H*width n) E + 10*v+(v+v+width n)+2*area (v+v) n m g ≤
      Header.NodeClock.room N+2*E+resident v n m g H := by
  unfold high ReverseBank.total resident reserve
  split <;> omega

/-- With one dense payload per pair, the number of additions
fits in the input base, including the last failed decrement. -/
theorem square (v q H R : ℕ) (hv : v ≤ R) (steps : 2*H+3*q+1 ≤ R) :
    excess v q H ≤ 49*(R*R) ∧ reserve v ≤ 18*R := by
  have h := CounterTape.extra_le v
  have cap : price v+1 ≤ 46*R := by unfold price; omega
  have paid := Nat.mul_le_mul cap steps
  have a := Nat.mul_le_mul_right H (Nat.le_succ (price v))
  have b := Nat.mul_le_mul_right q (show CounterTape.extraCost v ≤ price v+1 by unfold price; omega)
  have same : (price v+1)*(2*H+3*q+1) =
      (price v+1)*(H+2*q+1)+(price v+1)*H+(price v+1)*q := by ring
  rw [same,mul_assoc 46] at paid
  have base := Nat.le_mul_of_pos_right R (show 0 < R by omega)
  unfold excess reserve
  constructor <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.trade
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.high_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.square
