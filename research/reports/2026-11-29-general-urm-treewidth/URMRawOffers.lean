import URMRawMeter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m j : ℕ}

def visitWork (u : Widths) (b s : List Bool) (x : Wire) :=
  fieldWork x.edges u.socket ⟨[],b⟩ + fieldWork x.regs u.cell ⟨[],s⟩

theorem edgeWork_le (n m : ℕ) (a : Bus m) (b : List Bool) :
    fieldWork (List.ofFn a) (marks (2+(n+1))) ⟨[],b⟩ ≤ 17*bankSize n m+2*m := by
  apply (fieldWork_le (List.ofFn a) (2+(n+1)) ⟨[],b⟩).trans
  rw [List.length_ofFn,bankSize]
  exact le_of_eq (by ring)

theorem visitWork_le (x : PinWord n m j) (b s : List Bool) :
    visitWork (widths n m) b s (wire x) ≤
      17*(bankSize n m+j*cellBits n m)+2*(m+j) := by
  have a := edgeWork_le n m x.edges b
  have z := fieldWork_le (List.ofFn x.regs) (cellBits n m) ⟨[],s⟩
  rw [List.length_ofFn] at z
  exact (Nat.add_le_add a z).trans (le_of_eq (by ring))

/-- Both files and clocks are restored between visits. Charge
the third socket pass even when the block ignores its bypass. -/
def opWork (u : Widths) (b s : List Bool) (x : Op) :=
  visitWork u b s x.left + visitWork u b s x.right +
    fieldWork x.left.edges u.socket ⟨[],b⟩

theorem opWork_le (w : Block n m j) (b s : List Bool) :
    opWork (widths n m) b s (encode w) ≤
      17*(3*bankSize n m+2*j*cellBits n m)+2*(3*m+2*j) := by
  have a := Nat.add_le_add (visitWork_le w.left b s) (visitWork_le w.right b s)
  exact (Nat.add_le_add a (edgeWork_le n m w.left.edges b)).trans (le_of_eq (by ring))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.edgeWork_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.visitWork_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.opWork_le
