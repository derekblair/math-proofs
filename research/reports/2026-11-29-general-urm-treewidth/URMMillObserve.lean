import URMStorageDrive

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)
open Routing
open Memory.Frame (marks)

variable {n m j : ℕ}

/-- Observe the core at the two split ports of selectArithmetic.
The split, assembly and following switch are already on the
port counter. This projection charges none of them again. -/
def atPorts (u xs ys : List Bool) :=
  let x := Spindle.scoreHeads ⟨u,[]⟩ ⟨xs,[]⟩
  let y := Spindle.scoreHeads x.socket ⟨ys,[]⟩
  (compute (Spindle.strips x.output) (Spindle.strips y.output)).work

theorem ports_cost (x y : Cell n m) :
    atPorts (marks (2+(n+1))) (record (cellLayout n m) x) (record (cellLayout n m) y) =
      coreCost n m := by
  let h : Head := ⟨marks (2+(n+1)),[]⟩
  obtain ⟨tx,l,_⟩ := Spindle.scoreHeads_spec h ⟨record (cellLayout n m) x,[]⟩
  obtain ⟨_,r,_⟩ := Spindle.scoreHeads_spec h ⟨record (cellLayout n m) y,[]⟩
  unfold h at tx l r
  simp only [atPorts,tx,l,r,parts_eq,compute_eq]

def atIssue (u : List Bool) (v : Files) (w : Raw.Op) :=
  let a := portCopy w.left.base
  let e := portCopy w.left.edges
  let l := portCopy u
  let r := portCopy l.kept
  let x := readPin l.made v ⟨a.kept,e.kept,w.left.regs⟩
  let y := readPin r.made x.files w.right
  atPorts r.kept x.bits y.bits

theorem issue_cost {v : Files} {b s : List Bool} (ok : readyFiles v n m b s)
    (w : Block n m j) :
    atIssue (marks (2+(n+1))) v (Raw.encode w) = coreCost n m := by
  obtain ⟨left,one,_⟩ := readPin_spec ok w.left
  obtain ⟨right,two,_⟩ := readPin_spec one w.right
  have eta (x : Wire) : Wire.mk x.base x.edges x.regs = x := by rfl
  simp only [atIssue,Raw.encode,portCopy_eq,duplicate_eq,eta,left,right,ports_cost]

def atDeck (u : Deck) := atIssue u.socket u.files (instruction u.clocks u.program).1.value

theorem deck_cost {u : Deck} {s : HeadTape.Stage} (ok : Fits u n m j s) :
    atDeck u = coreCost n m := by
  have h := (instruction_spec n m j ⟨s.saved,s.pass.rest⟩).1
  simp only [atDeck,ok.time,ok.code,ok.socket,h]
  exact issue_cost ok.files _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.ports_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.issue_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.deck_cost
