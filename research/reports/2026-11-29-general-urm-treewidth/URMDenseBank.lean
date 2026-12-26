import URMDenseColumns

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
open Sequential Assembly Routing KeyBits
structure PairData (w n : ℕ) where
  tag : Bus w
  socket : Bus (2+(n+1))
  force : Bool
  permit : Bool

structure Packed (w m : ℕ) where
  tags : Fin m → Bus w
  input : List Bool
  force : Bus m
  permit : Bus m

variable {w n : ℕ}

/-- The socket reader is only a projection to fixed positions.
Use the first bit on absent pairs, and the full socket elsewhere. -/
def partitionRows (m g : ℕ) (xs : List (Bool × PairData w n)) : Output (Packed w m) :=
  let names := column m PairData.tag xs
  let words := column m PairData.socket xs
  let q := bitColumn m PairData.force xs
  let d := bitColumn m PairData.permit xs
  let neg := complement xs
  let u := bitColumn g (fun a : PairData w n => ((socketLayout n).parse a.socket).required) neg.value
  let bank := fun i => (socketLayout n).parse (words.value i)
  ⟨⟨names.value,List.ofFn u.value ++ frames (socketLayout n) bank,q.value,d.value⟩,
    names.gates + words.gates + q.gates + d.gates + neg.gates + u.gates⟩

def partitionCost (w n m g : ℕ) := 1+3*(m*(w+(2+(n+1))+2)+g)

theorem partitionRows_gates (m g : ℕ) (xs : List (Bool × PairData w n)) :
    (partitionRows m g xs).gates = xs.length * partitionCost w n m g := by
  simp only [partitionRows,column_gates,bitColumn_gates,complement,List.length_map,partitionCost]
  ring

variable {V : Type} [LinearOrder V]

def pairSocket (n : ℕ) (a : Input V) (e : Sym2 V) : Socket n :=
  ⟨decide (e ∈ a.required),decide (e ∈ a.allowed),biased n (a.weight e)⟩

def pairData (p : BitField (Sym2 V) w) (n : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (e : Sym2 V) : PairData w n :=
  ⟨p.bits e,(socketLayout n).write (pairSocket n a e),decide (e ∈ Q),decide (e ∈ D)⟩

variable [Fintype V]

def referenceBank (p : BitField (Sym2 V) w) (n : ℕ) (E : Finset (Sym2 V))
    (a : Input V) (Q D : Finset (Sym2 V)) : Packed w E.card :=
  ⟨fun i => p.bits (edgeArray (numbering E) i),fullInput n E a,
    flags (numbering E) Q,flags (numbering E) D⟩

theorem partitionRows_value (p : BitField (Sym2 V) w) (n : ℕ) (E : Finset (Sym2 V))
    (a : Input V) (Q D : Finset (Sym2 V)) :
    (partitionRows E.card (outside E).card (marked E (pairData p n a Q D))).value =
      referenceBank p n E a Q D := by
  simp only [partitionRows,complement_value,column_value,bitColumn_value,pairData,
    (socketLayout n).recover]
  <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.partitionRows_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.partitionRows_value
