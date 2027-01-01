import URMRawMeter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m j : ℕ}

/-- Full pick charges already include the field reads. Both
restored files and the clocks are the same for the two pins
and for the final bypass. -/
def pickPair (u : Widths) (b s : List Bool) (x : Wire) :=
  (loadPick x.edges u.socket b).data.work + (loadPick x.regs u.cell s).data.work

theorem pickPair_le (x : PinWord n m j) (b s : List Bool) :
    pickPair (widths n m) b s (wire x) ≤
      32*(bankSize n m+j*cellBits n m)+9*(m+j)+6 := by
  have a := (loadPick_spec m (2+(n+1)) x.edges b).2.2.2
  have c := (loadPick_spec j (cellBits n m) x.regs s).2.2.2
  exact (Nat.add_le_add a c).trans (le_of_eq (by unfold bankSize; ring))

def pickFive (u : Widths) (b s : List Bool) (x : Op) :=
  pickPair u b s x.left + pickPair u b s x.right +
    (loadPick x.left.edges u.socket b).data.work

theorem pickFive_le (w : Block n m j) (b s : List Bool) :
    pickFive (widths n m) b s (encode w) ≤
      32*(3*bankSize n m+2*j*cellBits n m)+9*(3*m+2*j)+15 := by
  have a := Nat.add_le_add (pickPair_le w.left b s) (pickPair_le w.right b s)
  have c := (loadPick_spec m (2+(n+1)) w.left.edges b).2.2.2
  exact (Nat.add_le_add a c).trans (le_of_eq (by unfold bankSize; ring))

def blockBill (s : State) :=
  let x := readCode s.clocks.row s.program
  codeWork s.clocks.row s.program +
    pickFive ⟨s.clocks.socket,x.clocks.cell⟩ s.bank s.file x.value

def finalBill (s : State) :=
  let x := readWire s.clocks.row s.program
  wireWork s.clocks.row s.program +
    pickPair ⟨s.clocks.socket,x.clocks.cell⟩ s.bank s.file x.value

theorem blockBill_le (n m j : ℕ) (s : HeadTape.Stage) :
    blockBill (snapshot n m j s) ≤
      32*(blockBits n m j+(3*bankSize n m+2*j*cellBits n m))+9*(3*m+2*j)+29 := by
  let h : Cursor := ⟨s.saved,s.pass.rest⟩
  have a := codeWork_le n m j h
  have b := pickFive_le (fetch (blockLayout n m j) h.src).value s.bank s.pass.stack
  simp only [blockBill,snapshot,control,readCode_port]
  exact (Nat.add_le_add a b).trans (by omega)

theorem finalBill_le (n m j : ℕ) (s : HeadTape.Stage) :
    finalBill (snapshot n m j s) ≤
      32*(pinBits n m j+(bankSize n m+j*cellBits n m))+9*(m+j)+12 := by
  let h : Cursor := ⟨s.saved,s.pass.rest⟩
  have a := wireWork_le n m j h
  have b := pickPair_le (fetch (pinLayout n m j) h.src).value s.bank s.pass.stack
  simp only [finalBill,snapshot,control,readWire_port]
  exact (Nat.add_le_add a b).trans (by omega)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.pickPair_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.pickFive_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.blockBill_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.finalBill_le
