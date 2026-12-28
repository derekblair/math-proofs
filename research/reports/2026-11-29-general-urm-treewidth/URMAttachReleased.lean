import URMAttachAligned
import URMAttachLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Returns Linker Linker.Producer KeyBits
variable {b k h n m : ℕ}

/-- From the released bits, with arbitrary trailing bits. The
ordered keys are those used by the producer to form the next
layer. Full also asserts exhaustion at every internal node. -/
theorem released (o : Outline b k) (N : ℕ) (le : nodes (description n m o) ≤ N)
    (buf : Buffer ((k+1)+(k+1)) h n m) (tail : List Bool) :
    let data := description n m o
    let z := execute b N (Spool.generate n m o tail).out buf
    Full data buf ∧
      z.1.1.1.value.value.value.rows.map Prod.fst = (keys m (openTree o)).map encodeKey ∧
      z.1.2.1 = JobTape.treeWork data buf ∧ z.2 = treeCost data buf := by
  have ok := Frames.description_fits n m o
  have run := IndexTape.execute_tape (description n m o) ok N le tail buf
  have bits := (Spool.generate_spec n m o tail).1
  simp only [wordProduce_eq,write_eq] at bits
  have sync := generated n m o buf
  simp only [bits,execute_eq,run.1,run.2]
  refine ⟨sync.1,sync.2,rfl,?_⟩
  exact fee_tape (description n m o) ok N le tail buf

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.released
