import URMCodeSource

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open KeyBits Routing

def rowMask (b n m : ℕ) (x : Bus (rowWidth b n m)) : Fin b → Bool :=
  let p := (Canon.layout b n m).parse x
  fun i => p.1 i 0

theorem rowMask_eq {b n m : ℕ} (s : Row b n m) :
    rowMask b n m ((rowField b n m).bits s) = s.1 := by
  rw [rowMask,Canon.parse_row] <;> rfl

/-- Use a bound independent of the activity bits. The input mask
can be changed without transporting a dependent fit certificate. -/
def runMask {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E)
    (gate : (Fin (b+q) → Bus d) → Output Bool) (size : b+q < 2^d) :=
  filterBits a f gate (pin_capacity a f size)

/-- The generator and the admission array fan out from one fetched
payload. An insertion always has one more register than the child. -/
def insertBits (b n m : ℕ) (x : Bus (rowWidth b n m)) :=
  let a := rowMask b n m x
  runMask a (insertion m) (insertGate b n m x) (fits_word b b (m+1))

def jointWidth (b n k m j : ℕ) := rowWidth b n m + rowWidth b k j

/-- In a join the split between rows is fixed. Both proposals and
restrictions use the activity of the left row. -/
def joinBits (b n k m j : ℕ) (z : Bus (jointWidth b n k m j)) :=
  let x := front (rowWidth b n m) (rowWidth b k j) z
  let y := back (rowWidth b n m) (rowWidth b k j) z
  let a := rowMask b n m x
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  runMask a f (joinGate b n k m j x y) (fits_word b b (m+j))

variable {b n k m j : ℕ} (s : Row b n m) (t : Row b k j)

def insertInput := useChild ((rowField b n m).bits s) (insertBits b n m)

def joinInput := useChild (concatenate ((rowField b n m).bits s) ((rowField b k j).bits t))
    (joinBits b n k m j)

theorem insertInput_eq (fit : Fintype.card (Introduce.Domain s) < 2^slotDepth b b (m+1)) :
    insertInput s = addTraffic (rowWidth b n m + rowWidth b n m)
      (filterBits s.1 (insertion m) (insertGate b n m ((rowField b n m).bits s)) fit) := by
  simp only [insertInput,useChild_eq,insertBits,rowMask_eq] <;> rfl

theorem joinInput_eq (fit : Fintype.card (Pins s.1 (Fin m ⊕ Fin j)) < 2^slotDepth b b (m+j)) :
    joinInput s t = addTraffic (jointWidth b n k m j + jointWidth b n k m j)
      (filterBits s.1 finSumFinEquiv.symm
        (joinGate b n k m j ((rowField b n m).bits s) ((rowField b k j).bits t)) fit) := by
  simp only [joinInput,useChild_eq,joinBits,front_concat,back_concat,rowMask_eq,jointWidth] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.rowMask_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insertInput_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.joinInput_eq
