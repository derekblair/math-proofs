import URMRibbonTile

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Memory.Frame (marks spread discard)
open Routing

structure Sizes where
  exponent : List Bool
  recoverEdges : List Bool
  decisions : List Bool
  edges : List Bool
  cell : List Bool
  socket : List Bool
  bank : List Bool
  work : ℕ

/-- Two splits of the exponent give one word for program recovery
and two initial widths. Five splits give six uses of the edge count,
including the two factors of the square. -/
def expand (ns ms : List Bool) : Sizes :=
  let x := spread ns ⟨[],[],0⟩
  let y := spread x.second ⟨[],[],x.cost⟩
  let a := spread ms ⟨[],[],y.cost⟩
  let b := spread a.second ⟨[],[],a.cost⟩
  let c := spread b.second ⟨[],[],b.cost⟩
  let d := spread c.second ⟨[],[],c.cost⟩
  let e := spread d.second ⟨[],[],d.cost⟩
  let f := tile (true::d.first) ⟨true::e.first,true::true::y.first,e.cost+8⟩
  let h := tile e.second ⟨true::true::true::y.second,[],discard f.first f.cost+6⟩
  ⟨x.first,a.first,b.first,c.first,f.second,h.first,h.second,h.cost⟩

def sizeWork (n m : ℕ) :=
  14*n+2+35*m+5+8+(m+1)*(7*(m+1)+4)+1+3*(m+1)+1+6+m*(7*(2+(n+1))+4)+1

def sizes (n m : ℕ) : Sizes :=
  ⟨marks n,marks m,marks m,marks m,marks (cellBits n m),
    marks (2+(n+1)),marks (bankSize n m),sizeWork n m⟩

theorem expand_eq (n m : ℕ) : expand (marks n) (marks m) = sizes n m := by
  simp only [expand,Extent.spread_zero,cell_tile,bank_tile,Memory.Frame.discard_eq,sizes,sizeWork]
  congr 1 <;> omega

theorem size_le (n m : ℕ) :
    sizeWork n m ≤ 64*cellBits n m+7*bankSize n m := by
  have h : sizeWork n m + (57*(m*m)+68*m+50*n+154) =
      64*cellBits n m+7*bankSize n m := by
    unfold sizeWork cellBits width bankSize
    ring
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.expand_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.size_le
