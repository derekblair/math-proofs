import URMForestPath
import URMKeyBitsEquality

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open KeyBits

abbrev Port (m : ℕ) := Fin m × Bool
abbrev Links (m : ℕ) := Port m → Port m → Bool
variable {m d : ℕ} {V : Type}

def endpoint (p : Fin m → V × V) (x : Port m) :=
  if x.2 then (p x.1).2 else (p x.1).1

def equalWord (a b : Bus d) : Output Bool :=
  let z := different (List.ofFn a) (List.ofFn b)
  ⟨Bool.xor z.value true,z.gates+1⟩

theorem equalWord_spec (a b : Bus d) : (equalWord a b).value = true ↔ a = b := by
  have flip (x : Bool) : Bool.xor x true = true ↔ x = false := by cases x <;> decide
  simp only [equalWord,flip,different_spec]
  exact ⟨fun h => List.ofFn_injective h,fun h => congrArg List.ofFn h⟩

theorem equalWord_gates (a b : Bus d) : (equalWord a b).gates = 2*d+1 := by
  simp only [equalWord,different_cost,List.length_ofFn,min_self]

/-- Each of the (2m)^2 cells uses two ANDs for the orientations, an
OR, a mask AND and a final OR. Every cell reads the previous layer. -/
def extendLinks (a : Links m) (i : Fin m) (useBit : Bool) : Output (Links m) :=
  ⟨fun x y => a x y || (useBit &&
    ((a x (i,false) && a (i,true) y) || (a x (i,true) && a (i,false) y))),
    (m*2)*(m*2)*5⟩

def cascade (a : Links m) (useBit : Fin m → Bool) : List (Fin m) → Output (Links m)
  | [] => ⟨a,0⟩
  | i::xs =>
    let r := cascade a useBit xs
    let z := extendLinks r.value i (useBit i)
    ⟨z.value,r.gates+z.gates⟩

theorem cascade_gates (a : Links m) (useBit : Fin m → Bool) (xs : List (Fin m)) :
    (cascade a useBit xs).gates = xs.length * ((m*2)*(m*2)*5) := by
  induction xs with
  | nil => simp [cascade]
  | cons i xs ih => simp only [cascade,extendLinks,ih,List.length_cons,Nat.succ_mul]

theorem cascade_spec (p : Fin m → V × V) (a : Links m)
    (base : ∀ x y, a x y = true ↔ endpoint p x = endpoint p y)
    (useBit : Fin m → Bool) (xs : List (Fin m)) (x y : Port m) :
    (cascade a useBit xs).value x y = true ↔
      Path p (enabled useBit xs) (endpoint p x) (endpoint p y) := by
  induction xs generalizing x y with
  | nil => rw [path_nil]; exact base x y
  | cons i xs ih =>
    rw [path_cons]
    simp only [cascade,extendLinks,Bool.or_eq_true,Bool.and_eq_true,ih] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.equalWord_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.equalWord_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.cascade_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.cascade_spec
