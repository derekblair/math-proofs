import URMSerialAdd
import URMSerialRegions

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {d : ℕ}

structure CountTape where
  tail : List Bool
  bits : List Bool
  gates : ℕ
  extra : ℕ

/-- The accumulator ends the pass. The residue can contain any
suffix, including other fields. The outgoing carry is discarded. -/
def readField (a : Bool) :
    List Bool → List Bool → List Bool → Bool → ℕ → ℕ → CountTape
  | x::xs, y::ys, s, c, g, p =>
    let z := cell x (a && y) c
    readField a xs ys (z.value.1::s) z.value.2 (g+1+z.gates) (p+7)
  | _, ys, s, _, g, p => ⟨ys,s,g,p+1⟩

theorem readField_eq (a : Bool) (x y : Bus d) (t s : List Bool) (c : Bool) (g p : ℕ) :
    let z := ripple d x (mask d a y).value c
    readField a (List.ofFn x) (List.ofFn y ++ t) s c g p =
      ⟨t,(List.ofFn z.value.1).reverse ++ s,g+6*d,p+7*d+1⟩ := by
  induction d generalizing s c g p with
  | zero => simp [readField,ripple]
  | succ d ih =>
    simp only [List.ofFn_succ,List.cons_append,readField,ih,mask,ripple,
      Fin.cases_zero,Fin.cases_succ,List.reverse_cons,List.append_assoc,
      List.singleton_append,cell,Nat.mul_succ]
    congr 1 <;> omega

/-- Test, read and move past one selector, then restore the new word. -/
def countStep (a : Bool) (u : CountTape) : CountTape :=
  let z := readField a u.bits u.tail [] false u.gates (u.extra+3)
  let r := HeadTape.restore z.bits [] z.extra
  ⟨z.tail,r.1,z.gates,r.2⟩

theorem countStep_eq (a : Bool) (x y : Bus d) (t : List Bool) (g p : ℕ) :
    countStep a ⟨List.ofFn y ++ t,List.ofFn x,g,p⟩ =
      ⟨t,List.ofFn (add d x (mask d a y).value).value,g+6*d,p+(3+passFee d)⟩ := by
  simp only [countStep,readField_eq,HeadTape.restore_eq,List.append_nil,
    List.reverse_reverse,List.length_reverse,List.length_ofFn,passFee,add]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.readField_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.countStep_eq
