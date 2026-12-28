import URMJobMeter
import URMSpoolTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
open OperandTape Returns Linker Linker.Template Linker.Producer Frames Sequential
variable {b w h n m k : ℕ}

/-- The second projection counts the actual calls at all three
arities. In particular the left return saves a block but gathers
nothing, and the right return uses the recovered left operands. -/
theorem fee_prefix (data : Script b w n m) (ok : Frames.Fits data)
    (buf : Buffer w h n m) (tail l r : List Bool) (saved : Saved) (a : Bill) (f : List Bool) :
    fee b (span data) (.down buf (tape data ++ tail) l r saved a,f) = treeWork data buf := by
  have seed := Marks.nest (seedField w n m) (Marks.action w n m) (fun _ => 2)
    (fun _ => 0) (Marks.action_eq (w := w) (n := n) (m := m))
  have one := Marks.nest (series (seedField w n m)) (Marks.batch (Marks.action w n m))
    actionPrice seedHeaders seed
  have two := Marks.nest (series (series (seedField w n m)))
    (Marks.batch (Marks.batch (Marks.action w n m))) (listPrice actionPrice)
    (listPrice seedHeaders) one
  unfold Marks.Exact at seed one two
  revert ok buf tail l r saved a f
  induction data with
  | leaf us xs =>
    intro ok buf tail l r saved a f
    simp only [span,fee_one,tape,List.cons_append,List.append_assoc,meteredStep,
      Marks.Head.drive_eq,Marks.payloads_eq us ok,seed,treeWork]
  | one c us xs ih =>
    intro ok buf tail l r saved a f
    simp only [span,fee_add,fee_one,march_add,march_one,tape,List.cons_append,
      List.append_assoc,advanceTape,meteredStep,step,put_pair,ih ok.1,
      march_prefix c ok.1,get_pair,OperandTape.route,Marks.Head.drive_eq,
      Marks.payloads_eq us ok.2,one,treeWork,zero_add]
  | two x y us xs ix iy =>
    intro ok buf tail l r saved a f
    simp only [span,fee_add,fee_one,march_add,march_one,tape,List.cons_append,
      List.append_assoc,advanceTape,meteredStep,step,put_pair,ix ok.1,iy ok.2.1,
      march_prefix x ok.1,march_prefix y ok.2.1,get_pair,OperandTape.route,
      storeBlock_eq,restore_block,Marks.Head.drive_eq,Marks.payloads_eq us ok.2.2,
      two,treeWork,zero_add,add_zero]

theorem fee_tape (data : Script b w n m) (ok : Frames.Fits data) (N : ℕ)
    (le : nodes data ≤ N) (tail : List Bool) (buf : Buffer w h n m) :
    fee b (2*N) (boot buf (tape data ++ tail) [] [] ⟨[],[]⟩,[]) = treeWork data buf := by
  have room : 2*N = 2*nodes data + (2*N-2*nodes data) := by omega
  rw [room,fee_add,march_tape data ok,fee_done,add_zero,← span_eq,fee_add]
  simp only [boot,put_pair,fee_prefix data ok,march_prefix data ok,fee_one,
    meteredStep,get_pair,OperandTape.route,add_zero]

theorem fee_release (n m N : ℕ) (o : Outline b k)
    (le : nodes (description n m o) ≤ N) (buf : Buffer ((k+1)+(k+1)) h n m) :
    fee b (2*N) (boot buf (Spool.generate n m o []).out [] [] ⟨[],[]⟩,[]) =
      treeWork (description n m o) buf := by
  have eq := (Spool.generate_spec n m o []).1
  simp only [wordProduce_eq,write_eq] at eq
  rw [eq]
  exact fee_tape _ (Frames.description_fits n m o) N le [] buf

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.fee_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.fee_tape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.fee_release
