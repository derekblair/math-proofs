import URMPulseResult
import URMPulseTotal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
open Dense Routing Linker
variable {m : ℕ} {α : Type}

/-- The two guard outcomes pay the same preparation. On an outside
requirement, emit only a disabled cell. The successful guard uses
the selected projection, which already includes the initial solve. -/
def sessionBill (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker : ℕ) (select : Maps m → Measured α) :=
  let p := x.result.value
  match (session n g s k).maps with
  | none => x.overhead + Producer.initialCost x.result + p.program.gates +
      p.program.value.tape.length + 3*g + 1 + 2*cellBits n m
  | some v => marker + (HeadTape.surcharge n g s + Allocation.cost x (select v))

theorem rejection_room (n m r : ℕ) :
    2*cellBits n m ≤ HeadTape.charge n m r m := by
  unfold HeadTape.charge HeadTape.walkFee HeadTape.evalFee pinBits
  omega

theorem bill_le (x : Allocation.Run m) (n g : ℕ) (s : Streams m) (k : Bus (m+1))
    (marker : ℕ) (select : Maps m → Measured α) (same : g = x.result.value.guard) :
    sessionBill x n g s k marker select ≤ marker +
      (HeadTape.surcharge n g s + Allocation.cost x (select (walkBits n g s k))) := by
  cases h : (HeadTape.screen g s.input false).1 with
  | false => simp only [sessionBill,session_eq,h,Bool.false_eq_true,if_false,le_refl]
  | true =>
    have room := rejection_room n m s.steps
    simp only [sessionBill,session_eq,h,if_true,HeadTape.surcharge,Allocation.cost,
      Producer.walkBill,Linker.bill]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.rejection_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.bill_le
