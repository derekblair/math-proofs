import URMRibbonUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open Memory.Frame (marks marks_succ)
open HeadTape (Cursor draw)

/-- The saved stack and the unread suffix partition the real
source, including during a padded read. -/
theorem cursor_size (d : ℕ) (h : Cursor) :
    (draw d h).2.saved.length+(draw d h).2.src.length =
      h.saved.length+h.src.length := by
  have e := congrArg List.length (HeadTape.draw_spec d h).2.2.1
  simpa only [HeadTape.contents,List.length_append,List.length_reverse] using e

def fieldSpace (timer : List Bool) (h : Cursor) (held renewed : List Bool) :=
  h.saved.length+h.src.length+timer.length+held.length+renewed.length

/-- At a cut after j marks of d+j, the input and renewed
timers together still have d+j bits. Exactly j scratch bits
have been pushed. No assumption on source length. -/
theorem cut_prefix (d j i : ℕ) (h : Cursor) (s : List Bool) (p : ℕ) :
    cut (marks (d+j)) h (marks i) s p =
      cut (marks d) (draw j h).2 (marks (i+j))
        ((List.ofFn (draw j h).1).reverse ++ s) (p+j) := by
  induction j generalizing i h s p with
  | zero => simp only [add_zero,draw,List.ofFn_zero,List.reverse_nil,List.nil_append]
  | succ j ih =>
    rw [show d+j.succ = d+j+1 by omega,marks_succ (d+j),cut,← marks_succ i,ih]
    simp only [draw,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    rw [show i+1+j = i+j.succ by omega,show p+1+j = p+j.succ by omega]

theorem cut_space (d j i : ℕ) (h : Cursor) (s : List Bool) :
    fieldSpace (marks d) (draw j h).2 ((List.ofFn (draw j h).1).reverse ++ s) (marks (i+j)) =
      fieldSpace (marks (d+j)) h s (marks i)+j := by
  simp only [fieldSpace,cursor_size,List.length_append,List.length_reverse,
    List.length_ofFn,Extent.marks_length]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.cursor_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.cut_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.cut_space
