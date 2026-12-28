import URMFusedTrace
import URMAttachAligned
import URMOperandRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open OperandTape Returns Linker Linker.Template Frames
variable {b w h n m : ℕ}

/-- The paired linker truncates mismatched streams. The two
independent writers need equality only at actual node returns.
Use the left child's final buffer when entering the right child. -/
theorem matches_prefix (data : Script b w n m) (ok : Frames.Fits data)
    (buf : Buffer w h n m) (full : Attach.Full data buf) (tail l r : List Bool)
    (saved : Saved) (a : Bill) (f : List Bool) :
    Matches b (span data) (.down buf (tape data ++ tail) l r saved a,f) := by
  have seed := Marks.nest (seedField w n m) (Marks.action w n m) (fun _ => 2)
    (fun _ => 0) (Marks.action_eq (w := w) (n := n) (m := m))
  have one := Marks.nest (series (seedField w n m)) (Marks.batch (Marks.action w n m))
    actionPrice seedHeaders seed
  have two := Marks.nest (series (series (seedField w n m)))
    (Marks.batch (Marks.batch (Marks.action w n m))) (listPrice actionPrice)
    (listPrice seedHeaders) one
  unfold Marks.Exact at seed one two
  revert ok buf full tail l r saved a f
  induction data with
  | leaf us xs =>
    intro ok buf full tail l r saved a f
    simp only [span,matches_one,tape,List.cons_append,List.append_assoc,advance,Attach.advance,
      fields_eq,Marks.Head.drive_eq,Marks.payloads_eq us ok,seed,leaf_ready h us xs full.1]
  | one c us xs ih =>
    intro ok buf full tail l r saved a f
    have pay := one_ready (assemble c buf).value.rows us xs full.2.1 full.2.2.1
    simp only [span,matches_add,matches_one,march_add,march_one,tape,List.cons_append,
      List.append_assoc,advanceTape,meteredStep,Returns.step,put_pair,ih ok.1 buf full.1,
      march_prefix c ok.1,advance,Attach.advance,get_pair,onReturn,Attach.onReturn,
      fields_eq,Marks.Head.drive_eq,Marks.payloads_eq us ok.2,one,pay,true_and,and_true]
      <;> repeat' constructor
  | two x y us xs ix iy =>
    intro ok buf full tail l r saved a f
    let left := (assemble x buf).value
    have pay := two_ready left.rows (assemble y left.buf).value.rows us xs
      full.2.2.1 full.2.2.2.1 full.2.2.2.2.1
    have sub := iy ok.2.1 left.buf full.2.1
    dsimp only [left] at pay sub
    simp only [span,matches_add,matches_one,march_add,march_one,tape,List.cons_append,
      List.append_assoc,advanceTape,meteredStep,Returns.step,put_pair,ix ok.1 buf full.1,sub,
      march_prefix x ok.1,march_prefix y ok.2.1,advance,Attach.advance,get_pair,
      onReturn,Attach.onReturn,OperandTape.route,storeBlock_eq,restore_block,
      fields_eq,Marks.Head.drive_eq,Marks.payloads_eq us ok.2.2,two,pay,true_and,and_true]
      <;> repeat' constructor

theorem matches_tape (data : Script b w n m) (ok : Frames.Fits data)
    (N : ℕ) (le : nodes data ≤ N) (tail : List Bool) (buf : Buffer w h n m)
    (full : Attach.Full data buf) :
    Matches b (2*N) (boot buf (tape data ++ tail) [] [] ⟨[],[]⟩,[]) := by
  have room : 2*N = 2*nodes data + (2*N-2*nodes data) := by omega
  rw [room,matches_add,march_tape data ok]
  refine ⟨?_,matches_done _ _ _ _ _ _ _ _⟩
  rw [← span_eq,matches_add]
  simp only [boot,put_pair,matches_prefix data ok buf full,march_prefix data ok,matches_one,
    advance,Attach.advance,get_pair,onReturn,Attach.onReturn,true_and,and_true]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.matches_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.matches_tape
