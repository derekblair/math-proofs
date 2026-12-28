import URMRibbonPlug

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
variable {n m j : ℕ}

/-- Only the left edge list is requested twice. Fork before
consuming it on the first pass. The two sweeps have separate locks. -/
def copyEdges (x : Lead n m) : Lead n m × List Bool :=
  let u := duplicate x.edges
  ({x with edges := u.kept},u.made)

theorem copy_eq (x : Lead n m) : copyEdges x = (x,x.edges) := by
  simp only [copyEdges,duplicate_eq] <;> rfl

def perform (u : Widths) (b s : List Bool) (w : Instruction n m) :
    HeadTape.Access n m × Widths :=
  let l := copyEdges w.left
  let x := lookupLead u b s l.1
  let y := lookupLead x.2 x.1.bank x.1.stack w.right
  let a := arithmetic x.1.scan.out.value y.1.scan.out.value
  let c := HeadTape.run w.alt a.best a.prod
  let v := bypassLead y.2.socket y.1.bank w.left.base l.2
  let z := HeadTape.run w.skip v.1.scan.out.value c.1.value
  (⟨⟨⟨z.1.value,x.1.scan.out.gates+y.1.scan.out.gates+a.gates+c.1.gates+
    v.1.scan.out.gates+z.1.gates⟩,x.1.scan.reads+y.1.scan.reads+v.1.scan.reads⟩,
    v.1.home,y.1.stack,x.1.extra+y.1.extra+v.1.extra+c.2+z.2+a.extra⟩,⟨v.2,y.2.cell⟩)

theorem perform_eq (b s : List Bool) (w : Block n m j) :
    perform (widths n m) b s (unpack w) =
      (Serial.issue b s w,widths n m) := by
  simp only [perform,unpack,copy_eq,lookup_eq]
  simp only [widths,flatten,bypass_eq,Serial.issue]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.copy_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.perform_eq
