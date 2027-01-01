import URMRibbonDown
import URMRibbonUp

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Memory.Frame (marks)
variable {n m : ℕ}

def runDown (w : Bus (n+1)) (k : Bus (m+1)) (js : List Bool) (a : Supply)
    (q d : Bus m) (x : Bus (m+1)) :=
  let h := marker js
  let z := sweepDown w k h.1 a h.2 q d x 0 0 0 (2*(m+1)+0)
  (retire m z.1,z.2)

def runUp (w : Bus (n+1)) (k : Bus (m+1)) (js : List Bool) (a : Supply)
    (q d x : Bus m) :=
  let bits := emit [] (List.ofFn x)
  let h := marker js
  let z := sweepUp w k h.1 a h.2 bits.1 q d ⟨⟨zero (m+1),0⟩,0,0⟩
    (2*(m+1)+2*bits.2+0)
  (retire m z.1,z.2)

theorem runDown_eq (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1))
    (p : ℕ) (q d : Bus m) (x : Bus (m+1)) :
    runDown w k (marks m) (ready n m r t b p) q d x =
      (Serial.downward (query n m r t b w k) q d x,ready n m r t b (p+m*probeReserve n m r)) := by
  simp only [runDown,marker_eq,sweepDown_eq,Serial.downward]
  rw [retire_eq] <;> rw [descend_size,marker_size]

theorem runUp_eq (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1))
    (p : ℕ) (q d x : Bus m) :
    runUp w k (marks m) (ready n m r t b p) q d x =
      (Serial.upward (query n m r t b w k) q d x,ready n m r t b (p+m*probeReserve n m r)) := by
  simp only [runUp,marker_eq,sweepUp_eq,Serial.upward]
  rw [retire_eq] <;> rw [ascend_size,marker_size]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.runDown_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.runUp_eq
