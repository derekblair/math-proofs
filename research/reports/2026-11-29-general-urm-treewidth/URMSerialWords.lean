import URMSerialAdd
import URMSerialConstants

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open HeadTape
variable {d n : ℕ}

def plusWord (xs ys : List Bool) : Mixed :=
  let z := sumPass id id 0 xs ys false
  ⟨z.bits,z.gates,z.extra⟩

theorem plus_eq (x y : Bus d) :
    plusWord (List.ofFn x) (List.ofFn y) =
      ⟨List.ofFn (add d x y).value,5*d,passFee d⟩ := by
  simp only [plusWord,sumPass_eq,add,id,zero_add] <;> rfl

def masked (a b : Bool) (xs ys : List Bool) : Mixed :=
  let z := sumPass (fun x => a && x) (fun y => b && y) 2 xs ys false
  ⟨z.bits,z.gates,z.extra⟩

theorem masked_eq (a b : Bool) (x y : Bus d) :
    masked a b (List.ofFn x) (List.ofFn y) =
      ⟨List.ofFn (combine d a b x y).value,7*d,passFee d⟩ := by
  simp only [masked,sumPass_eq,combine,mask,add] <;> rfl

def choose (a : Bool) (xs ys : List Bool) : Mixed :=
  let z := mix a xs ys [] 0 0
  let t := restore z.bits [] z.extra
  ⟨t.1,z.gates,t.2⟩

theorem choose_eq (a : Bool) (x y : Bus d) :
    choose a (List.ofFn x) (List.ofFn y) =
      ⟨List.ofFn (selectBus d a x y).value,3*d,passFee d⟩ := by
  simp only [choose,mix_eq,restore_eq,List.append_nil,List.reverse_reverse,
    List.length_reverse,List.length_ofFn,selectBus_spec,passFee,zero_add]
  congr 1 <;> omega

/-- The carry is retained, the entire sum tape is released. -/
def compareWord (xs ys : List Bool) : Output Bool × ℕ :=
  let z := sumPass id (fun y => Bool.xor y true) 1 xs ys true
  (⟨z.carry,z.gates⟩,dropWord z.bits z.extra)

def compareFee (d : ℕ) := passFee d + 3*d+1

theorem compare_eq (x y : Bus (n+1)) :
    compareWord (List.ofFn x) (List.ofFn y) =
      (wins n x y,compareFee (n+1)) := by
  simp only [compareWord,sumPass_eq,dropWord_eq,List.length_ofFn,
    wins,invert,ripple_gates,id,compareFee]
  <;> congr 2 <;> omega

def scored (xs ys : List Bool) : Mixed :=
  let s := plusWord xs ys
  let a := fork (fun last _ => last) s.bits
  let t := plusWord a.kept a.made
  ⟨t.bits,s.gates+t.gates,s.extra+a.extra+t.extra⟩

def scoreFee (d : ℕ) := passFee d + forkFee d + passFee d

theorem scored_eq (x y : Bus (n+1)) :
    scored (List.ofFn x) (List.ofFn y) =
      ⟨List.ofFn (scoreSum n x y).value,10*(n+1),scoreFee (n+1)⟩ := by
  simp only [scored,plus_eq,bias_fork,scoreFee,scoreSum]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.plus_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.masked_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.choose_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.compare_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.scored_eq
