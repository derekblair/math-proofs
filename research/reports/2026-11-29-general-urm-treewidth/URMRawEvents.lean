import URMRawOffers

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

def blockWork (s : State) :=
  let x := readCode s.clocks.row s.program
  codeWork s.clocks.row s.program +
    opWork ⟨s.clocks.socket,x.clocks.cell⟩ s.bank s.file x.value

def finalWork (s : State) :=
  let x := readWire s.clocks.row s.program
  wireWork s.clocks.row s.program +
    visitWork ⟨s.clocks.socket,x.clocks.cell⟩ s.bank s.file x.value

theorem blockWork_le (n m j : ℕ) (s : HeadTape.Stage) :
    blockWork (snapshot n m j s) ≤
      17*(blockBits n m j+(3*bankSize n m+2*j*cellBits n m))+2*(7+3*m+2*j) := by
  let h : Cursor := ⟨s.saved,s.pass.rest⟩
  have a := codeWork_le n m j h
  have b := opWork_le (fetch (blockLayout n m j) h.src).value s.bank s.pass.stack
  simp only [blockWork,snapshot,control,readCode_port]
  exact (Nat.add_le_add a b).trans (le_of_eq (by ring))

theorem finalWork_le (n m j : ℕ) (s : HeadTape.Stage) :
    finalWork (snapshot n m j s) ≤
      17*(pinBits n m j+(bankSize n m+j*cellBits n m))+2*(3+m+j) := by
  let h : Cursor := ⟨s.saved,s.pass.rest⟩
  have a := wireWork_le n m j h
  have b := visitWork_le (fetch (pinLayout n m j) h.src).value s.bank s.pass.stack
  simp only [finalWork,snapshot,control,readWire_port]
  exact (Nat.add_le_add a b).trans (le_of_eq (by ring))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.blockWork_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.finalWork_le
