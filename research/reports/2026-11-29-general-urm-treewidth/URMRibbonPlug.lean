import URMRibbonInstruction
import URMRibbonSweep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open Memory.Frame (marks)
variable {n m j : ℕ}

structure Widths where
  socket : List Bool
  cell : List Bool

def widths (n m : ℕ) : Widths := ⟨marks (2+(n+1)),marks (cellBits n m)⟩

/-- A new lock for the register sweep gives it precedence over
the sockets. Both widths are returned by their respective scans. -/
def lookupLead (u : Widths) (b s : List Bool) (x : Lead n m) :
    HeadTape.Access n m × Widths :=
  let e := choose (socketLayout n)
    (fun v => ⟨v.allowed,⟨v.weight,x.base.data.residue⟩⟩) x.base u.socket x.edges b
  let z := choose (cellLayout n m) id e.1.scan.out.value u.cell x.regs s
  (⟨⟨⟨z.1.scan.out.value,e.1.scan.out.gates+z.1.scan.out.gates⟩,
    e.1.scan.reads+z.1.scan.reads⟩,e.1.home,z.1.home,e.1.extra+z.1.extra⟩,⟨e.2,z.2⟩)

theorem lookup_eq (b s : List Bool) (x : PinWord n m j) :
    lookupLead (widths n m) b s (flatten x) =
      (HeadTape.readPin b s x,widths n m) := by
  simp only [lookupLead,flatten,widths,choose_eq,HeadTape.readPin]

def bypassLead (u b : List Bool) (x : Cell n m) (es : List Bool) :
    HeadTape.Pick n m × List Bool :=
  let z := choose (socketLayout n) (fun v => ⟨v.required,x.data⟩) x u es b
  let y := z.1.scan
  (⟨⟨⟨⟨Bool.xor y.out.value.live true,y.out.value.data⟩,y.out.gates+1⟩,y.reads⟩,
    z.1.home,z.1.extra⟩,z.2)

theorem bypass_eq (b : List Bool) (x : PinWord n m j) :
    bypassLead (marks (2+(n+1))) b x.base (List.ofFn x.edges) =
      (HeadTape.readSkip b x,marks (2+(n+1))) := by
  simp only [bypassLead,choose_eq,HeadTape.readSkip]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.lookup_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.bypass_eq
