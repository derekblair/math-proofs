import URMAttachTrace
import URMIndexInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Linker Linker.Producer KeyBits Dense Sequential
open Returns (boot nodes argWidth)
variable {b w h k n m : ℕ}

/-- Read the final state, both older counters and the attachment
charge from one sample. -/
def execute (b N : ℕ) (s : List Bool) (buf : Buffer w h n m) :=
  let z := sample b (2*N) (boot buf s [] [] ⟨[],[]⟩,[])
  ((IndexTape.result s buf z.1.1.1,z.1.1.2,z.1.2),z.2)

theorem execute_eq (b N : ℕ) (s : List Bool) (buf : Buffer w h n m) :
    (execute b N s buf).1 = IndexTape.execute b N s buf := by
  simp only [execute,sample_eq,IndexTape.execute]

def link (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) : IndexTape.Linked m × ℕ :=
  let h := Selector.addrWidth N (t+1)
  let a := execute (t+1) N s (emptyBuffer ((k+1)+(k+1)) h n m)
  let p := IndexTape.seal t a.1.1.1.value.value.value
  let z := layoutWith g ps ds p.1.value
  (⟨(⟨z.value,(p.1.gates+a.1.1.1.value.value.gates)+z.gates⟩,a.1.1.2),
    a.1.2.1,a.1.2.2,p.2⟩,a.2)

theorem link_eq (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) :
    (link t N g m ps ds s).1 = IndexTape.finish t N g m ps ds s := by
  simp only [link,execute_eq,IndexTape.finish]

theorem link_bound (t N g m : ℕ) (o : Outline (t+1) k)
    (ds : List (PairData ((k+1)+(k+1)) n)) (le : nodes (description n m o) ≤ N) :
    let z := link t N g m (pairs o) ds (Spool.generate n m o []).out
    let W := argWidth ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
    z.2 ≤ rate W * (Template.tape (description n m o)).length + 8*z.1.jobs := by
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  have bits := (Spool.generate_spec n m o []).1
  simp only [wordProduce_eq,write_eq] at bits
  have price : (link t N g m (pairs o) ds (Spool.generate n m o []).out).2 =
      treeCost (description n m o) buf := by
    change fee (t+1) (2*N) (boot buf (Spool.generate n m o []).out [] [] ⟨[],[]⟩,[]) = _
    rw [bits]
    exact fee_tape _ (Frames.description_fits n m o) N le [] buf
  simp only [price,link_eq,IndexTape.finish_jobs,JobTape.fee_release n m N o le]
  exact (Nat.le_add_right _ _).trans (tree_balance (description n m o) buf)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.execute_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.link_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.link_bound
