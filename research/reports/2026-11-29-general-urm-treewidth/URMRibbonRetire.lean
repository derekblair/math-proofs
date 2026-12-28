import URMRibbonMarker

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
variable {m : ℕ}

theorem shifted (m : ℕ) (s : List Bool) : (Pulse.shift m s).2 = false::s := by
  simp only [Pulse.shift,HeadTape.read_home]

theorem descend_size (p : Test m) (j : ℕ) (s : List Bool)
    (q d : Bus m) (x : Bus (m+1)) (g l v f : ℕ) :
    (Serial.descend p j s q d x g l v f).marks.length = s.length+j := by
  induction j generalizing s q d x g l v f with
  | zero => rfl
  | succ j ih =>
    simp only [Serial.descend,ih,shifted,List.length_cons]
    omega

theorem ascend_size (p : Test m) (j : ℕ) (s xs : List Bool)
    (q d : Bus m) (acc : Measured (Bus (m+1))) (f : ℕ) :
    (Serial.ascend p j s xs q d acc f).marks.length = s.length+j := by
  induction j generalizing s xs q d acc f with
  | zero => rfl
  | succ j ih =>
    simp only [Serial.ascend,ih,shifted,List.length_cons]
    omega

/-- The fixed amount in the inherited ledger is independent of
the loop test. The machine pops until the marker stack is empty. -/
def retire {α : Type} (m : ℕ) (x : Pulse.Trace α) : Pulse.Trace α :=
  ⟨x.result,clearTape x.marks,x.target,x.extra+2*(2*m+1)⟩

theorem retire_eq {α : Type} (m : ℕ) (x : Pulse.Trace α)
    (h : x.marks.length = 2*m+1) : retire m x = Pulse.retire m x := by
  simp only [retire,Pulse.retire,clear_eq,HeadTape.release_all h]

theorem marker_size (m : ℕ) : (Pulse.tape m 0).length+m = 2*m+1 := by
  simp only [Pulse.tape,Pulse.pad_size,List.length_cons,List.length_nil]
  omega

def markerWork (m : ℕ) := 7*m+3+m*(24*m+5)+3*(2*m+1)+1

theorem marker_le (n m : ℕ) : markerWork m ≤ 24*Routing.cellBits n m := by
  have h : markerWork m+(30*m+24*n+65) = 24*Routing.cellBits n m := by
    unfold markerWork Routing.cellBits width
    ring
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.shifted
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.descend_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.ascend_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.retire_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.marker_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.marker_le
