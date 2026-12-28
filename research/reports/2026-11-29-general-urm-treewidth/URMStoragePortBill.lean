import URMStorageTerminal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

variable {n m j : ℕ} {b s : List Bool} {v : Files}

theorem pin_ports (ok : readyFiles v n m b s) (x : PinWord n m j) :
    let d := 2+(n+1)
    forkFee d+(readPin (marks d) v (wire x)).ports ≤ edgeBudget n m := by
  have h := (stepped_spec ok.1 x.edges).1
  simp only [readPin,wire,h]
  exact chooseEdge_le x.base (List.ofFn x.edges) ⟨[],b⟩

/-- The remaining two copies are of a cell and an edge mask.
The pair of splits in arithmetic includes both timer copies. -/
theorem issue_ports (ok : readyFiles v n m b s) (w : Block n m j) :
    (issue (marks (2+(n+1))) v (encode w)).1.ports ≤ localFee n m := by
  obtain ⟨l,next,_⟩ := readPin_spec ok w.left
  have r := (readPin_spec next w.right).1
  have p := pin_ports ok w.left
  have q := pin_ports next w.right
  have cost := arithmetic_le w.alt (plug b s w.left).out.value (plug b s w.right).out.value
  have eta (x : Wire) : Wire.mk x.base x.edges x.regs = x := by rfl
  have base : (wire w.left).base.length = cellBits n m := record_length _ _
  have mask : (wire w.left).edges.length = m := by simp only [wire,List.length_ofFn]
  have size := cell_ge n m
  simp only [issue,encode,portCopy_eq,duplicate_eq,eta,l,r,base,mask,Extent.marks_length]
  simp only [localFee,edgeBudget,forkFee] at p q ⊢
  omega

theorem step_ports {z : Deck} {a : HeadTape.Stage} (ok : Fits z n m j a) :
    (stepDeck z).ports ≤ z.ports+localFee n m := by
  have x := (instruction_spec n m j ⟨a.saved,a.pass.rest⟩).1
  simp only [stepDeck,ok.time,ok.code,ok.socket,x]
  exact Nat.add_le_add_left (issue_ports ok.files _) _

theorem terminal_ports {z : Deck} {a : HeadTape.Stage} (ok : Fits z n m j a) :
    (terminal z).ports ≤ z.ports+edgeBudget n m := by
  have x := (pin_spec n m j ⟨a.saved,a.pass.rest⟩).1
  simp only [terminal,ok.time,ok.code,ok.socket,x,portCopy_eq,duplicate_eq,Extent.marks_length]
  exact Nat.add_le_add_left (pin_ports ok.files _) _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.pin_ports
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.issue_ports
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.step_ports
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.terminal_ports
