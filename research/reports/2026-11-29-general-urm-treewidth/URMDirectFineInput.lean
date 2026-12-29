import URMDirectFineReads
import URMPreorderMotion

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
open Linker.Producer Linker.Allocation.Preorder
open Sequential.Serial.Ribbon
variable {α : Type} {t k : ℕ}

/-- A bulk specification of the individual left moves, including the
order of the newly freed cells. No reads from the suffix are needed. -/
theorem read_bits (ys xs g : List Bool) :
    Motion.Path ⟨ys ++ xs,g⟩ (2*ys.length) ⟨xs,ys.reverse ++ g⟩ := by
  induction ys generalizing g with
  | nil => exact .idle _
  | cons y ys ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(ys.length+1) = 2+2*ys.length by omega]
    exact .chain (.read y _ g) (ih (y::g))

def InputTrace (f : Ports α) (o : Outline (t+1) k) (xs g : List Bool) (z : α) : Prop :=
  let ys := outlineBits o
  let s := State.down (ys ++ xs) [false,false] (Sequential.Serial.Memory.Frame.marks (k+1)) z
  ∀ i, let v := pause f i s
    ∃ a b, ys = a ++ b ∧ unread v.1 = b ++ xs ∧
      2*a.length ≤ v.2 ∧ v.2 + 2*b.length ≤ charge o+6 ∧
      Motion.Path ⟨ys ++ xs,g⟩ (2*a.length) ⟨unread v.1,a.reverse ++ g⟩ ∧
      Motion.Path ⟨unread v.1,a.reverse ++ g⟩ (2*b.length) ⟨xs,ys.reverse ++ g⟩ ∧
      Spindle.cells ⟨unread v.1,a.reverse ++ g⟩ = xs.length + (ys.length+g.length)

/-- At any pause the executed and remaining moves are paid separately.
The suffix is still present even after the final return tag. -/
theorem input_trace (f : Ports α) (o : Outline (t+1) k) (xs g : List Bool) (z : α) :
    InputTrace f o xs g z := by
  delta InputTrace
  intro ys s i v
  obtain ⟨left,q,right,total⟩ := split_pause f (full_path f o xs z)
    (fun j => wait_done f j _ _ _ _) i
  obtain ⟨good,b,hb,cost⟩ := read_path f right (by intro e; cases e)
  obtain ⟨_,a,ha,paid⟩ := read_path f left good
  change unread v.1 = b ++ xs at hb
  change ys ++ xs = a ++ unread v.1 at ha
  rw [hb,← List.append_assoc] at ha
  have parts : ys = a ++ b := List.append_cancel_right ha
  refine ⟨a,b,parts,hb,paid,(Nat.add_le_add_left cost v.2).trans total.le,?_,?_,?_⟩
  · rw [hb,parts,List.append_assoc]
    exact read_bits a _ _
  · rw [hb,parts,List.reverse_append,List.append_assoc]
    exact read_bits b _ _
  · simp only [Spindle.cells,hb,parts,List.length_append,List.length_reverse]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.read_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.input_trace
