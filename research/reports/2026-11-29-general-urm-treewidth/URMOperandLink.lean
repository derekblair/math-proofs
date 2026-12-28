import URMOperandStop
import URMOperandDepth
import URMSpoolInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open Returns Linker Linker.Template Linker.Producer Dense Sequential
variable {k n : ℕ}

/-- All three outputs come from one traversal. The returned free
list is an observation of the tape, with no extra scan at halt. -/
def finishTape (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) :
    Output (Streams m) × ℕ × List Bool :=
  let h := Selector.addrWidth N (t+1)
  let a := execute (t+1) N s (emptyBuffer ((k+1)+(k+1)) h n m)
  let p := sealCatalog t a.1.value.value.value
  let z := layoutWith g ps ds p.value
  (⟨z.value,(p.gates+a.1.value.value.gates)+z.gates⟩,a.2)

theorem finish_eq (t N g m : ℕ) (o : Outline (t+1) k)
    (ds : List (PairData ((k+1)+(k+1)) n))
    (le : nodes (description n m o) ≤ N) (tail : List Bool) :
    let data := description n m o
    let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
    let s := (Spool.generate n m o tail).out
    finishTape t N g m (pairs o) ds s =
      ((Returns.link t N g m (pairs o) ds s).value.value,spent data buf,dirt data buf []) := by
  have eq := (Spool.generate_spec n m o tail).1
  simp only [wordProduce_eq,write_eq] at eq
  simp only [finishTape,Returns.link,eq,execute_eq (description n m o)
    (Frames.description_fits n m o) N le]

theorem finish_bounds (t N g m : ℕ) (o : Outline (t+1) k)
    (ds : List (PairData ((k+1)+(k+1)) n))
    (le : nodes (description n m o) ≤ N) (tail : List Bool) :
    let w := (k+1)+(k+1)
    let h := Selector.addrWidth N (t+1)
    let s := (wordProduce n m o).val.value.value.script tail
    let old := measured (t+1) N s.1 (emptyBuffer w h n m)
    let z := finishTape t N g m (pairs o) ds (Spool.generate n m o tail).out
    z.2.1 ≤ 2*old.2 ∧ z.2.2.length ≤ turns (description n m o) * capacity (t+1) w h n m := by
  simp only [finish_eq t N g m o ds le tail,wordProduce_eq,write_eq,
    measured_eq (description n m o) (Frames.description_fits n m o) N le,
    dirt_length,List.length_nil,max_eq_right (Nat.zero_le _)]
  exact ⟨spent_le _ _,peak_bound n m o _⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.finish_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.finish_bounds
