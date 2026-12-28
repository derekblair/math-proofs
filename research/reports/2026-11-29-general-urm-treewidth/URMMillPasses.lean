import URMShuttleRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

variable {d : ℕ}

/-- Count the dispatches returned by the same loop that supplies
the result. Widths are only needed for its specification. -/
def multiplyBits (xs ys : List Bool) : List Bool × ℕ :=
  let z := runAtoms (.dispatch (start xs ys empty)) 0
  (z.1.acc.live,z.2)

theorem multiplyBits_eq (x y : Bus d) :
    multiplyBits (List.ofFn x) (List.ofFn y) =
      (List.ofFn (multiply d x d y).value,cost d d) := by
  obtain ⟨_,eq,_⟩ := runAtoms_product x y empty
  rw [multiplyBits,eq] <;> rfl

def sumBits (xs ys : List Bool) : List Bool × ℕ :=
  let z := Shuttle.word .plus xs ys false
  (z.bits,z.work)

def jointBits (a b : Bool) (xs ys : List Bool) : List Bool × ℕ :=
  let z := Shuttle.word (.joint a b) xs ys false
  (z.bits,z.work)

def muxBits (a : Bool) (xs ys : List Bool) : List Bool × ℕ :=
  let z := Shuttle.word (.switch a) xs ys false
  (z.bits,z.work)

theorem sumBits_eq (x y : Bus d) :
    sumBits (List.ofFn x) (List.ofFn y) = (List.ofFn (add d x y).value,19*d+2) := by
  rw [sumBits,Shuttle.word_eq,pair_eq] <;> rfl

theorem jointBits_eq (a b : Bool) (x y : Bus d) :
    jointBits a b (List.ofFn x) (List.ofFn y) =
      (List.ofFn (Circuit.combine d a b x y).value,21*d+2) := by
  rw [jointBits,Shuttle.word_eq,pair_eq] <;> rfl

theorem muxBits_eq (a : Bool) (x y : Bus d) :
    muxBits a (List.ofFn x) (List.ofFn y) =
      (List.ofFn (selectBus d a x y).value,17*d+2) := by
  rw [muxBits,Shuttle.word_eq,pair_eq] <;> rfl

def passBoth (l r : Bool) (xs ys zs : List Bool) : List Bool × ℕ :=
  let a := muxBits l zs ys
  let b := muxBits r a.1 xs
  (b.1,a.2+b.2)

theorem passBoth_eq (l r : Bool) (x y z : Bus d) :
    passBoth l r (List.ofFn x) (List.ofFn y) (List.ofFn z) =
      (List.ofFn (bypassBits l r x y z),34*d+4) := by
  simp only [passBoth,muxBits_eq,bypassBits]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.multiplyBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.sumBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.jointBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.muxBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.passBoth_eq
