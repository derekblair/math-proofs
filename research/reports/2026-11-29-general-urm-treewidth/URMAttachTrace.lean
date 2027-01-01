import URMAttachRun
import URMJobTrace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open OperandTape Returns Linker Linker.Template Frames
open Sequential (Readout)
variable {b w h n m : ℕ}

theorem fee_one (b : ℕ) (z : Device w h n m) : fee b 1 z = (advance b z).2 := by
  simp only [fee,sample,add_zero]

theorem fee_add (b i j : ℕ) (z : Device w h n m) :
    fee b (i+j) z = fee b i z + fee b j (march b i z) := by
  induction i generalizing z with
  | zero => simp only [zero_add,fee,sample,march]
  | succ i ih => rw [Nat.succ_add,fee_succ,ih,fee_succ,march,add_assoc]

theorem fee_done (b j : ℕ) (out : Tally (Readout (Output (Pool w h n m))))
    (l r : List Bool) (saved : Saved) (extra : ℕ) (f : List Bool) :
    fee b j (.done out l r saved extra,f) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [fee_succ,advance,advanceTape,meteredStep,step,ih,zero_add]

/-- The right subtree starts at the buffer returned by the first.
The scan receives exactly the operands returned by restore. -/
theorem fee_prefix (data : Script b w n m) (ok : Frames.Fits data)
    (buf : Buffer w h n m) (tail l r : List Bool) (saved : Saved) (a : Bill) (f : List Bool) :
    fee b (span data) (.down buf (tape data ++ tail) l r saved a,f) = treeCost data buf := by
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
    simp only [span,fee_one,tape,List.cons_append,List.append_assoc,advance,
      Marks.Head.drive_eq,Marks.payloads_eq us ok,seed,seeds_eq,through,treeCost]
  | one c us xs ih =>
    intro ok buf tail l r saved a f
    simp only [span,fee_add,fee_one,march_add,march_one,tape,List.cons_append,
      List.append_assoc,advanceTape,meteredStep,step,put_pair,ih ok.1,
      march_prefix c ok.1,advance,get_pair,onReturn,Marks.Head.drive_eq,
      Marks.payloads_eq us ok.2,one,single_eq,through,treeCost,zero_add]
  | two x y us xs ix iy =>
    intro ok buf tail l r saved a f
    simp only [span,fee_add,fee_one,march_add,march_one,tape,List.cons_append,
      List.append_assoc,advanceTape,meteredStep,step,put_pair,ix ok.1,iy ok.2.1,
      march_prefix x ok.1,march_prefix y ok.2.1,advance,get_pair,onReturn,OperandTape.route,
      storeBlock_eq,restore_block,Marks.Head.drive_eq,Marks.payloads_eq us ok.2.2,
      two,paired_eq,through,treeCost,zero_add,add_zero]

theorem fee_tape (data : Script b w n m) (ok : Frames.Fits data) (N : ℕ)
    (le : nodes data ≤ N) (tail : List Bool) (buf : Buffer w h n m) :
    fee b (2*N) (boot buf (tape data ++ tail) [] [] ⟨[],[]⟩,[]) = treeCost data buf := by
  have room : 2*N = 2*nodes data + (2*N-2*nodes data) := by omega
  rw [room,fee_add,march_tape data ok,fee_done,add_zero,← span_eq,fee_add]
  simp only [boot,put_pair,fee_prefix data ok,march_prefix data ok,fee_one,
    advance,get_pair,onReturn,add_zero]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.fee_one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.fee_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.fee_done
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.fee_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.fee_tape
