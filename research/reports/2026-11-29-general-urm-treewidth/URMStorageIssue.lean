import URMStoragePin
import URMDecisionSwitch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- The first bank and register sweeps hand their heads to the
second. The bypass then takes the returned bank a third time.
The copies, splits and assembly passes have their own meter. -/
def issue (u : List Bool) (v : Files) (w : Op) : Value × List Bool :=
  let a := portCopy w.left.base
  let e := portCopy w.left.edges
  let l := portCopy u
  let r := portCopy l.kept
  let x := readPin l.made v ⟨a.kept,e.kept,w.left.regs⟩
  let y := readPin r.made x.files w.right
  let c := Decision.selectArithmetic r.kept w.alt x.bits y.bits
  let z := bypassPin y.files a.made e.made
  let o := Decision.switchCell w.skip z.bits c.1.1
  let p := a.extra+e.extra+(l.extra+x.ports)+(r.extra+y.ports)+c.2+z.ports+o.2
  (⟨o.1,z.files,p⟩,c.1.2)

theorem issue_spec {v : Files} {n m j : ℕ} {b s : List Bool}
    (ok : readyFiles v n m b s) (w : Block n m j) :
    let z := issue (marks (2+(n+1))) v (encode w)
    let k := 3*bankSize n m+2*j*cellBits n m
    z.1.bits = record (cellLayout n m) (issueBlock b s w).out.value ∧
      z.2 = marks (2+(n+1)) ∧ readyFiles z.1.files n m b s ∧
      z.1.files.work ≤ v.work+(32*k+9*(3*m+2*j)+15) ∧
      z.1.files.space ≤ v.space+7*k := by
  obtain ⟨left,one,f,g⟩ := readPin_spec ok w.left
  obtain ⟨right,two,h,i⟩ := readPin_spec one w.right
  obtain ⟨skip,three,k,l⟩ := bypassPin_spec two w.left
  have eta (x : Wire) : Wire.mk x.base x.edges x.regs = x := by rfl
  simp only [issue,encode,portCopy_eq,duplicate_eq,eta,left,right,Decision.selectArithmetic_eq,
    arithmetic_eq,combine_eq,skip,Decision.switchCell_eq,mixWords_eq]
  refine ⟨rfl,rfl,three,?_,?_⟩
  · refine k.trans ((Nat.add_le_add_right (h.trans (Nat.add_le_add_right f _)) _).trans ?_)
    exact le_of_eq (by ring)
  · refine l.trans ((Nat.add_le_add_right (i.trans (Nat.add_le_add_right g _)) _).trans ?_)
    exact le_of_eq (by ring)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.issue_spec
