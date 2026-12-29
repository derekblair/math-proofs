import URMDirectControl

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
open KeyBits (tag tag_length)
open Linker.Producer
variable {t k : ℕ} {α : Type} (f : Ports α)

theorem append_field (i : ℕ) (xs ys : List Bool) :
    tag i xs ++ ys = tag i (xs ++ ys) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tag,List.cons_append,ih,tag]

theorem span_eq (o : Outline (t+1) k) :
    span o + 1 = 2*total (fun _ => 1) (openTree o) := by
  induction o <;> simp only [span,openTree,total] <;> omega

theorem charge_le (o : Outline (t+1) k) :
    charge o + 10 ≤ 19*(outlineBits o).length := by
  induction o <;>
    simp only [charge,outlineBits,tag_length,List.length_cons,List.length_append,
      List.length_ofFn,List.length_nil] <;> omega

/-- Restore the arbitrary caller stack and the original unary
clock. In the join case the next descent starts at the exact
remainder returned by the left traversal. -/
theorem run_prefix (o : Outline (t+1) k) (xs s : List Bool) (z : α) (p : ℕ) :
    run f (span o) ⟨.down,outlineBits o ++ xs,s,Sequential.Serial.Memory.Frame.marks (k+1),z,p⟩ =
      ⟨.up,xs,s,Sequential.Serial.Memory.Frame.marks (k+1),fold f o z,p+charge o⟩ := by
  induction o generalizing xs s z p with
  | leaf => rfl
  | join l r il ir =>
    simp only [span,run_add,run_one,outlineBits,List.cons_append,List.append_assoc,
      step,il,ir,fold,charge]
    congr 1 <;> omega
  | add i u ih | drop i u ih =>
    simp only [span,run_add,run_one,outlineBits,List.cons_append,append_field,
      step,saveTag_eq,ih,turn_plain,List.reverse_reverse,List.append_nil,
      List.length_reverse,tag_length,List.length_nil,fold,charge]
    congr 1 <;> omega
  | edge i j e u ih =>
    have size : (names e).length = 2*(k+1) := by
      simp only [names,List.length_append,List.length_ofFn,two_mul]
    simp only [span,run_add,run_one,outlineBits,List.cons_append,append_field,List.append_assoc,
      step,saveEdge_eq,ih,saved,turn_plain,List.reverse_reverse,List.append_nil,
      List.length_reverse,tag_length,List.length_nil,size,fold,charge]
    congr 1 <;> omega

theorem run_outline (o : Outline (t+1) k) (xs : List Bool) (z : α) :
    run f (2*total (fun _ => 1) (openTree o))
      (boot (Sequential.Serial.Memory.Frame.marks (k+1)) (outlineBits o ++ xs) z) =
      ⟨.done,xs,[],Sequential.Serial.Memory.Frame.marks (k+1),fold f o z,charge o+10⟩ := by
  rw [← span_eq,run_add,boot,run_prefix,run_one,step]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.append_field
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.span_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.charge_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.run_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.run_outline
