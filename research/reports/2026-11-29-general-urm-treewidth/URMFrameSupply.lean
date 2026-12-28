import URMFrameInterface
import URMFrameProgress

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest.TableTape KeyBits KeyBits.Canon Linker.Template
variable {b : ℕ}

/-- Make the next call's slot tape on a separate stack. The other
copy is consumed by the reader, including its masks loop. -/
def invoke (bs xs : List Bool) : List Bool × Read :=
  let s := spread bs ⟨[],[],0⟩
  let z := read s.second xs
  (s.first,{ z with cost := z.cost+s.cost })

theorem invoke_shorter (bs xs : List Bool) :
    (invoke bs xs).2.rest.length < (true::xs).length :=
  read_shorter (spread bs ⟨[],[],0⟩).second xs

theorem invoke_eq (b : ℕ) (xs : List Bool) :
    invoke (marks b) xs =
      let z := read (marks b) xs
      (marks b,{ z with cost := z.cost+(7*b+1) }) := by
  have h := spread_eq b 0 0 0
  simp only [zero_add] at h
  change spread (marks b) ⟨[],[],0⟩ = _ at h
  simp only [invoke,h]

def rate (p : Payload b) := fee p + (7*b+1)
def payment (a : Program.State b) := rate (payload a)
def allowance (b : ℕ) := budget b + (7*b+1)

theorem payment_le (a : Program.State b) (h : Good (labelOf a)) :
    payment a ≤ allowance b := Nat.add_le_add_right (rowCost_le a h) _

theorem invoke_key (a : Program.State b) (h : Good (labelOf a)) (tail : List Bool) :
    invoke (marks b) (encodeKey a ++ tail) =
      (marks b,⟨encodeKey a,encodeKey a,tail,payment a⟩) := by
  rw [invoke_eq,read_key a h]
  <;> rfl

theorem invoke_payload (p : Payload b) (l : p.privateCount ≤ 3*b) (r : p.edgeCount ≤ 3*b)
    (tail : List Bool) :
    let w := (payloadField b).write p
    invoke (marks b) (w ++ tail) = (marks b,⟨w,w,tail,rate p⟩) := by
  simp only [invoke_eq,read_payload p l r,rate]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.invoke_shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.invoke_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.payment_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.invoke_key
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.invoke_payload
