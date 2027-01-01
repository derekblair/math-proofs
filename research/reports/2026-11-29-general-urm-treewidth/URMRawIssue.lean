import URMRawBypass

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m j : ℕ}

structure Op where
  skip : Bool
  alt : Bool
  left : Wire
  right : Wire

def encode (w : Block n m j) : Op :=
  ⟨w.skip,w.alt,wire w.left,wire w.right⟩

/-- The bypass consumes its own copies of both seed and edge mask.
Register selectors are consumed only once. -/
def dispatchBits (u : Widths) (b s : List Bool) (w : Op) : Access :=
  let base := duplicate w.left.base
  let mask := duplicate w.left.edges
  let x := lookupWire u b s ⟨base.kept,mask.kept,w.left.regs⟩
  let y := lookupWire x.clocks x.bank x.stack w.right
  let c := combine y.clocks.socket w.alt x.bits y.bits
  let v := skipWord c.2 y.bank base.made mask.made
  ⟨mixWords w.skip v.bits c.1,v.file,y.stack,⟨v.timer,y.clocks.cell⟩,
    x.reads+y.reads+v.reads⟩

theorem dispatch_eq (b s : List Bool) (w : Block n m j) :
    dispatchBits (widths n m) b s (encode w) =
      let z := issueBlock b s w
      Access.mk (record (cellLayout n m) z.out.value) b s (widths n m) z.reads := by
  have eta (x : Wire) : Wire.mk x.base x.edges x.regs = x := by rfl
  simp only [dispatchBits,encode,duplicate_eq,eta,lookupWire_eq]
  simp only [widths,wire,combine_eq,skipWord_eq,mixWords_eq,issueBlock]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.dispatch_eq
