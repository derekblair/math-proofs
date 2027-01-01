import URMIndexExecute
import URMOperandLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker Linker.Producer KeyBits Dense Sequential
variable {k n : ℕ}

/-- Separate the jobs, the repeated insertions with setup and drain,
and the terminal scan of the root. -/
structure Linked (m : ℕ) where
  previous : Output (Streams m) × ℕ × List Bool
  jobs : ℕ
  tables : ℕ
  terminal : ℕ

def finish (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) : Linked m :=
  let h := Selector.addrWidth N (t+1)
  let a := execute (t+1) N s (emptyBuffer ((k+1)+(k+1)) h n m)
  let p := seal t a.1.1.value.value.value
  let z := layoutWith g ps ds p.1.value
  ⟨(⟨z.value,(p.1.gates+a.1.1.value.value.gates)+z.gates⟩,a.1.2),a.2.1,a.2.2,p.2⟩

theorem finish_previous (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) :
    (finish t N g m ps ds s).previous = OperandTape.finishTape t N g m ps ds s := by
  simp only [finish,result_eq,seal_eq,OperandTape.finishTape]

theorem finish_jobs (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) :
    let h := Selector.addrWidth N (t+1)
    let buf := emptyBuffer ((k+1)+(k+1)) h n m
    (finish t N g m ps ds s).jobs = JobTape.fee (t+1) (2*N) (boot buf s [] [] ⟨[],[]⟩,[]) :=
  job_eq (t+1) N s (emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m)

theorem finish_tables (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) :
    let z := finish t N g m ps ds s
    z.tables ≤ 15*z.jobs^2 :=
  access_bound (t+1) N s (emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m)

theorem finish_terminal (t N g m : ℕ) (o : Outline (t+1) k)
    (ds : List (PairData ((k+1)+(k+1)) n)) (le : nodes (description n m o) ≤ N) :
    let z := finish t N g m (pairs o) ds (Spool.generate n m o []).out
    z.terminal ≤ 11*keyWidth (t+1)+4+7*z.jobs := by
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  have runEq := execute_tape (description n m o) (Frames.description_fits n m o) N le [] buf
  have bits := (Spool.generate_spec n m o []).1
  simp only [wordProduce_eq,write_eq] at bits
  dsimp only [buf] at runEq
  simp only [finish,bits,runEq.1,runEq.2]
  exact seal_le t (description n m o) buf

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.finish_previous
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.finish_jobs
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.finish_tables
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.finish_terminal
