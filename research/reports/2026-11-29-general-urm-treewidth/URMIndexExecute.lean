import URMIndexRun
import URMIndexRoot
import URMJobTrace
import URMOperandStop

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker Sequential
open OperandTape (Device)
variable {b w h n m : ℕ}

abbrev Report (w h n m : ℕ) :=
  Tally (Readout (Output (Pool w h n m))) × ℕ × List Bool

def result (s : List Bool) (buf : Buffer w h n m) : Device w h n m → Report w h n m
  | (.done out _ _ _ extra,f) => (out,extra,f)
  | _ => (⟨⟨⟨⟨buf,[]⟩,0⟩,s,0⟩,0,0,0⟩,0,[])

/-- Read the program, job work and table access work from the
same run, including the free part of the waiting tape. -/
def execute (b N : ℕ) (s : List Bool) (buf : Buffer w h n m) :=
  let z := sample b (2*N) (boot buf s [] [] ⟨[],[]⟩,[])
  (result s buf z.1.1,z.1.2,z.2)

theorem result_eq (b N : ℕ) (s : List Bool) (buf : Buffer w h n m) :
    (execute b N s buf).1 = OperandTape.execute b N s buf := by
  simp only [execute,sample_state,OperandTape.execute]
  generalize OperandTape.march b (2*N) (boot buf s [] [] ⟨[],[]⟩,[]) = z
  obtain ⟨a,f⟩ := z
  cases a <;> rfl

theorem job_eq (b N : ℕ) (s : List Bool) (buf : Buffer w h n m) :
    (execute b N s buf).2.1 = JobTape.fee b (2*N) (boot buf s [] [] ⟨[],[]⟩,[]) :=
  congrArg Prod.snd (sample_agrees b (2*N) (boot buf s [] [] ⟨[],[]⟩,[])).1

theorem access_bound (b N : ℕ) (s : List Bool) (buf : Buffer w h n m) :
    (execute b N s buf).2.2 ≤ 15*(execute b N s buf).2.1^2 := by
  rw [job_eq]
  exact (sample_agrees b (2*N) (boot buf s [] [] ⟨[],[]⟩,[])).2

theorem execute_tape (data : Script b w n m) (ok : Frames.Fits data)
    (N : ℕ) (le : nodes data ≤ N) (tail : List Bool) (buf : Buffer w h n m) :
    let z := execute b N (Linker.Template.tape data ++ tail) buf
    z.1.1.value.value = assemble data buf ∧ z.2.1 = JobTape.treeWork data buf := by
  simp only [result_eq,OperandTape.execute_eq data ok N le,observe_eq data ok N le,
    job_eq,JobTape.fee_tape data ok N le] <;> exact ⟨rfl,rfl⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.result_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.job_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.access_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.execute_tape
