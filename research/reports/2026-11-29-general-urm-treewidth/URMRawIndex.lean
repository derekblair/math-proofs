import URMRawMasks

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
variable {d : ℕ}

/-- Retain the old index until the subtraction carry selects
the next word. The same carry drives the mask commitment. -/
def debitIndex (x y : List Bool) : List Bool × Bool :=
  let a := duplicate x
  let b := sumPass id (fun z => Bool.xor z true) 1 a.made y true
  ((Serial.choose b.carry b.bits a.kept).bits,b.carry)

theorem debitIndex_eq (x y : Bus d) :
    debitIndex (List.ofFn x) (List.ofFn y) =
      (List.ofFn (balance x y).value.1,(balance x y).value.2) := by
  simp only [debitIndex,duplicate_eq,sumPass_eq,Serial.choose_eq,balance,Circuit.invert,id] <;> rfl

/-- Mask the probe count before adding it into the rank. -/
def creditIndex (a : Bool) (x y : List Bool) : List Bool :=
  (sumPass (fun z => a && z) id 1 x y false).bits

theorem creditIndex_eq (a : Bool) (x y : Bus d) :
    creditIndex a (List.ofFn x) (List.ofFn y) = List.ofFn (offset a x y).value := by
  simp only [creditIndex,sumPass_eq,offset,mask,add,id] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.debitIndex_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.creditIndex_eq
