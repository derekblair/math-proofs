import URMFusedPrefix
import URMAttachReleased

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open Returns Linker Linker.Producer KeyBits
variable {b w h n m k : ℕ}

/-- Even a short observation is a prefix of some complete run.
Observation counts occur only in the harness. -/
theorem matches_any (data : Script b w n m) (ok : Frames.Fits data)
    (i : ℕ) (tail : List Bool) (buf : Buffer w h n m) (full : Attach.Full data buf) :
    Matches b i (boot buf (Template.tape data ++ tail) [] [] ⟨[],[]⟩,[]) := by
  have all := matches_tape data ok (nodes data+i) (Nat.le_add_right _ _) tail buf full
  have split : 2*(nodes data+i) = i+(2*nodes data+i) := by omega
  rw [split,matches_add] at all
  exact all.1

theorem sample_generated (o : Outline b k) (i : ℕ) (tail : List Bool)
    (buf : Buffer ((k+1)+(k+1)) h n m) :
    let z := (boot buf (Spool.generate n m o tail).out [] [] ⟨[],[]⟩,[])
    sample b i z = Attach.sample b i z := by
  have bits := (Spool.generate_spec n m o tail).1
  simp only [wordProduce_eq,write_eq] at bits
  simp only [bits]
  exact sample_eq _ _ _ (matches_any _ (Frames.description_fits n m o) i tail buf
    (Attach.generated n m o buf).1)

def execute (b N : ℕ) (s : List Bool) (buf : Buffer w h n m) :=
  let z := sample b (2*N) (boot buf s [] [] ⟨[],[]⟩,[])
  ((IndexTape.result s buf z.1.1.1,z.1.1.2,z.1.2),z.2)

theorem execute_eq (o : Outline b k) (N : ℕ) (tail : List Bool)
    (buf : Buffer ((k+1)+(k+1)) h n m) :
    execute b N (Spool.generate n m o tail).out buf =
      Attach.execute b N (Spool.generate n m o tail).out buf := by
  simp only [execute,Attach.execute,sample_generated]

theorem released (o : Outline b k) (N : ℕ) (le : nodes (description n m o) ≤ N)
    (buf : Buffer ((k+1)+(k+1)) h n m) (tail : List Bool) :
    let data := description n m o
    let z := execute b N (Spool.generate n m o tail).out buf
    z.1.1.1.value.value.value.rows.map Prod.fst = (keys m (openTree o)).map encodeKey ∧
      z.1.2.1 = JobTape.treeWork data buf ∧ z.2 = Attach.treeCost data buf := by
  simpa only [execute_eq] using (Attach.released o N le buf tail).2

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.matches_any
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.sample_generated
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.execute_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.released
