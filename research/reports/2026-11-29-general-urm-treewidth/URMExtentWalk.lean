import URMExtentDown
import URMExtentUp

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Memory.Frame (marks)
variable {n m : ℕ}

def runDown (w : Bus (n+1)) (k : Bus (m+1)) (js : List Bool) (a : Supply)
    (q d : Bus m) (x : Bus (m+1)) :=
  let z := sweepDown w k js a (Pulse.tape m 0) q d x 0 0 0 (2*(m+1)+0)
  (Pulse.retire m z.1,z.2)

def runUp (w : Bus (n+1)) (k : Bus (m+1)) (js : List Bool) (a : Supply)
    (q d x : Bus m) :=
  let bits := emit [] (List.ofFn x)
  let z := sweepUp w k js a (Pulse.tape m 0) bits.1 q d ⟨⟨zero (m+1),0⟩,0,0⟩
    (2*(m+1)+2*bits.2+0)
  (Pulse.retire m z.1,z.2)

theorem runDown_eq (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1))
    (p : ℕ) (q d : Bus m) (x : Bus (m+1)) :
    runDown w k (marks m) ⟨marks r,t,b,p⟩ q d x =
      (Serial.downward (fixedTest r t b w k) q d x,⟨marks r,t,b,p+m*(5*r+1+3)+1⟩) := by
  simp only [runDown,sweepDown_eq,Serial.downward]

theorem runUp_eq (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1))
    (p : ℕ) (q d x : Bus m) :
    runUp w k (marks m) ⟨marks r,t,b,p⟩ q d x =
      (Serial.upward (fixedTest r t b w k) q d x,⟨marks r,t,b,p+m*(5*r+1+3)+1⟩) := by
  simp only [runUp,sweepUp_eq,Serial.upward]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.runDown_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.runUp_eq
