import URMRibbonScore

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Memory.Frame (marks marks_succ tick tick_eq)
open Routing

/-- One mark controls a complete copy of the inner word.
The returned width is available to the next iteration. -/
def tile : List Bool → Memory.Frame.Pair → Memory.Frame.Pair
  | [], u => {u with cost := u.cost+1}
  | _::xs, u => tile xs (tick {u with cost := u.cost+3})

theorem tile_eq (a b i p : ℕ) :
    tile (marks a) ⟨marks b,marks i,p⟩ =
      ⟨marks b,marks (i+a*b),p+a*(7*b+4)+1⟩ := by
  induction a generalizing i p with
  | zero => simp [marks,tile]
  | succ a ih =>
    rw [marks_succ a,tile]
    simp only [tick_eq,ih]
    rw [show i+b+a*b = i+a.succ*b by ring,
      show p+3+7*b+1+a*(7*b+4)+1 = p+a.succ*(7*b+4)+1 by ring]

theorem cell_size (n m : ℕ) :
    n+1+1+(m+1)*(m+1) = cellBits n m := by unfold cellBits width; ring

theorem cell_tile (n m p : ℕ) :
    tile (true::marks m) ⟨true::marks m,true::true::marks n,p⟩ =
      ⟨marks (m+1),marks (cellBits n m),p+(m+1)*(7*(m+1)+4)+1⟩ := by
  simp only [← marks_succ,tile_eq,cell_size]

theorem bank_tile (n m p : ℕ) :
    tile (marks m) ⟨true::true::true::marks n,[],p⟩ =
      ⟨marks (2+(n+1)),marks (bankSize n m),p+m*(7*(2+(n+1))+4)+1⟩ := by
  have h := tile_eq m (n+1+1+1) 0 p
  rw [zero_add] at h
  rw [show n+1+1+1 = 2+(n+1) by omega] at h
  have e : true::true::true::marks n = marks (2+(n+1)) := by
    rw [show 2+(n+1) = n+1+1+1 by omega,marks_succ,marks_succ,marks_succ]
  rw [e]
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.tile_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.cell_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.cell_tile
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.bank_tile
