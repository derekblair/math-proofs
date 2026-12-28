import URMSerialScalar

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {d : ℕ}

/-- The original index must be available after subtraction. Use
a second copy and keep the comparison carry through the switch. -/
def subtract (x y : Bus d) : Output (Bus d × Bool) × ℕ :=
  let u := emit [] (List.ofFn x)
  let v := emit [] (List.ofFn y)
  let a := duplicate u.1
  let b := sumPass id (fun z => Bool.xor z true) 1 a.made v.1 true
  let c := choose b.carry b.bits a.kept
  let t := outputWord d c.bits
  (⟨(t.1,b.carry),b.gates+c.gates⟩,2*u.2+2*v.2+a.extra+b.extra+c.extra+t.2)

theorem subtract_eq (x y : Bus d) :
    subtract x y = (balance x y,48*d+7) := by
  simp only [subtract,emit_spec,List.append_nil,List.length_ofFn,
    duplicate_eq,sumPass_eq,choose_eq,outputWord_eq,balance,invert,
    ripple_gates,selectBus,id,passFee,forkFee]
  congr 1
  · congr 1 <;> omega
  · omega

def addOffset (a : Bool) (x y : Bus d) : Output (Bus d) × ℕ :=
  let u := emit [] (List.ofFn x)
  let v := emit [] (List.ofFn y)
  let b := sumPass (fun z => a && z) id 1 u.1 v.1 false
  let t := outputWord d b.bits
  (⟨t.1,b.gates⟩,2*u.2+2*v.2+b.extra+t.2)

theorem addOffset_eq (a : Bool) (x y : Bus d) :
    addOffset a x y = (offset a x y,18*d+2) := by
  simp only [addOffset,emit_spec,List.append_nil,List.length_ofFn,
    sumPass_eq,outputWord_eq,offset,mask,add, ripple_gates,id,passFee]
  congr 1
  · congr 1 <;> omega
  · omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.subtract_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.addOffset_eq
