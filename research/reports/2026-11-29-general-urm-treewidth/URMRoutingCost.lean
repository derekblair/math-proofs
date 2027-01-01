import URMRoutingTape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
/-- Both prices and both operand scans are paid on a skip as well.
The last summand includes the final pin even when there are no steps. -/
def price (n m r : ℕ) :=
  r * (priceP n m + priceA n m + 1) +
    muxPrice n m * (r*r + (3*m+2)*r + m)

theorem steps_gates {n m : ℕ} (b : Bank n m) (r : ℕ) (t : Bus (codeBits n m r)) :
    (steps b r t).gates + muxPrice n m * (m+r) = price n m r := by
  induction r with
  | zero => simp [steps,price]
  | succ j ih =>
    have h := ih (front (codeBits n m j) (blockBits n m j) t)
    simp only [steps,dispatch_gates]
    rw [show ∀ u : ℕ, u + blockPrice n m j + muxPrice n m * (m+(j+1)) =
        (u + muxPrice n m * (m+j)) +
          (blockPrice n m j + muxPrice n m) by intro u; ring,h]
    unfold price blockPrice
    ring

theorem evalBits_gates (n m r : ℕ) (t : Bus (tapeBits n m r))
    (x : Bus (spanBits (2+(n+1)) m)) :
    (evalBits n m r t x).gates = price n m r := by
  simp only [evalBits,connect_gates]
  exact steps_gates _ _ _

theorem resources_mono (n m : ℕ) {r L : ℕ} (le : r ≤ L) :
    tapeBits n m r ≤ tapeBits n m L ∧ price n m r ≤ price n m L := by
  rw [tapeBits_eq,tapeBits_eq,price,price]
  constructor <;> gcongr

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.steps_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.evalBits_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.resources_mono
