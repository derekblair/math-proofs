import URMRelaySelect
import URMStoragePin

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- Both pin selectors now use the elementary interpreter. The
choice of edge and the final register release are unchanged. -/
def pin (u : List Bool) (v : Files) (x : Wire) : Value × ℕ :=
  let a := selectRows x.edges [] v.bank
  let y := chooseEdge u x.base a.1.hit
  let c := selectRows x.regs [] v.regs
  let z := retireRegister ⟨y.1,[]⟩ c.1.hit
  (⟨z.out.live,⟨a.1.data,c.1.data⟩,y.2+z.work⟩,a.2+c.2)

def bypass (v : Files) (base edges : List Bool) : Value × ℕ :=
  let a := selectRows edges [] v.bank
  let z := retireBypass ⟨base,[]⟩ a.1.hit
  (⟨z.out.live,⟨a.1.data,v.regs⟩,z.work⟩,a.2)

theorem pin_eq (u : List Bool) (v : Files) (x : Wire) :
    (pin u v x).1 = readPin u v x ∧
      v.work+(pin u v x).2 ≤ (readPin u v x).files.work := by
  obtain ⟨a,e⟩ := selectRows_eq x.edges [] v.bank
  obtain ⟨b,r⟩ := selectRows_eq x.regs [] v.regs
  constructor
  · simp only [pin,readPin,stepped_eq,a,b]
  · simp only [pin,readPin,Files.work,stepped_eq]
    omega

theorem bypass_eq (v : Files) (base edges : List Bool) :
    (bypass v base edges).1 = bypassPin v base edges ∧
      v.work+(bypass v base edges).2 ≤ (bypassPin v base edges).files.work := by
  obtain ⟨a,e⟩ := selectRows_eq edges [] v.bank
  constructor
  · simp only [bypass,bypassPin,stepped_eq,a]
  · simp only [bypass,bypassPin,Files.work,stepped_eq]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.pin_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.bypass_eq
