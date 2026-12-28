import URMMillTrace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

def footprint (s : State) :=
  Spindle.cells s.src+Spindle.cells s.digits+Spindle.cells s.base+
    Spindle.cells s.acc+Spindle.cells s.saved+Spindle.cells s.out

def coveredCells (d : ℕ) (a : Head) := max d (Spindle.cells a)

def capacity (d r : ℕ) (s : State) :=
  coveredCells r s.src+coveredCells r s.digits+coveredCells d s.base+
    coveredCells d s.acc+coveredCells d s.saved+coveredCells d s.out

/-- A scratch output has a corresponding saved bit. Until
cleanup, every accumulator bit has a corresponding base bit. -/
def fits (d r : ℕ) (s : State) :=
  s.src.live.length+s.digits.live.length ≤ r ∧
  s.base.live.length+s.saved.live.length ≤ d ∧
  s.out.live.length ≤ s.saved.live.length ∧
  s.acc.live.length ≤ (match s.phase with
    | .load | .seed => 0
    | .clear | .halt => d
    | _ => s.base.live.length)

theorem start_fits (xs ys : List Bool) (f : Words) :
    fits xs.length ys.length (start xs ys f) := by
  simp [fits,start,mount,input]

theorem move_fits {s t : State} {p d r : ℕ} (go : move s = some (p,t)) (ok : fits d r s) :
    fits d r t := by
  obtain ⟨q,⟨ys,f⟩,⟨bs,g⟩,⟨xs,i⟩,⟨zs,k⟩,⟨us,j⟩,⟨vs,m⟩⟩ := s
  cases q with
  | halt => cases go
  | load =>
    cases ys <;> simp only [move,getBit] at go <;> cases go <;>
      simp only [fits,putBit,List.length_nil,List.length_cons] at ok ⊢ <;> omega
  | pick =>
    cases bs <;> simp only [move,getBit] at go <;> cases go <;>
      simp only [fits,List.length_nil,List.length_cons] at ok ⊢ <;> omega
  | seed | clear =>
    cases xs <;> simp only [move,getBit] at go <;> cases go <;>
      simp only [fits,putBit,List.length_nil,List.length_cons] at ok ⊢ <;> omega
  | row =>
    cases xs <;> cases zs <;> simp only [move,getBit,Spindle.popZero] at go <;> cases go <;>
      simp only [fits,putBit,List.length_nil,List.length_cons] at ok ⊢ <;> omega
  | back =>
    cases us <;> cases vs <;> simp only [move,getBit,Spindle.popZero] at go <;> cases go <;>
      simp only [fits,putBit,List.length_nil,List.length_cons] at ok ⊢ <;> omega

theorem pop_cells (d : ℕ) (b : Bool) (xs f : List Bool) :
    coveredCells d ⟨xs,b::f⟩ = coveredCells d ⟨b::xs,f⟩ := by
  simp only [coveredCells,Spindle.cells,List.length_cons]
  omega

theorem push_cells (d : ℕ) (b : Bool) (h : Head) (lt : h.live.length < d) :
    coveredCells d (putBit b h) = coveredCells d h := by
  simp only [coveredCells,Spindle.cells,putBit,List.length_cons,List.length_tail]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.start_fits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.move_fits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.pop_cells
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.push_cells
