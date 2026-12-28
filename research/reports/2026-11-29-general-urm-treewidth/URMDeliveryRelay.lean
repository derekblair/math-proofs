import URMRibbonUniform
import URMCounterPorts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery
open Forest.TableTape

/-- Generate and replay both tracks. Keep only the ordered readback
and pay the final pop loop on the now redundant memory. -/
def sendTape (xs : List Bool) : List Bool × ℕ :=
  let z := Memory.Frame.transfer xs
  (z.second,dropWord z.first z.cost)

def tapeFee (d : ℕ) := Memory.Frame.toll d + 3*d + 1

theorem sendTape_eq (xs : List Bool) :
    sendTape xs = (xs,tapeFee xs.length) := by
  simp only [sendTape,Memory.Frame.transfer_eq,dropWord_eq,tapeFee]

/-- At a fixed port array also pay a write and an advance at the
source and a read and an advance at the destination for every bit. -/
def sendBus {d : ℕ} (x : Bus d) : Bus d × ℕ :=
  let u := emit [] (List.ofFn x)
  let v := sendTape u.1
  let w := pull d v.1
  (w.value,v.2 + 2*u.2 + 2*w.reads)

def busFee (d : ℕ) := tapeFee d + 4*d

theorem sendBus_eq {d : ℕ} (x : Bus d) :
    sendBus x = (x,busFee d) := by
  simp only [sendBus,emit_spec,List.append_nil,List.length_ofFn,sendTape_eq,
    CounterTape.read_sum,busFee]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery.sendTape_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery.sendBus_eq
