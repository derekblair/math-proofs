import URMSequentialSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
open Routing Assembly URMTreewidth
def transfers (n m r len : ℕ) := mapReads n m r len + mapWrites n m r len

def slope (n m len : ℕ) :=
  (len+1)*(2 + 2*(cellBits n m + m) + 3*bankSize n m + cellBits n m)

def fixedCost (n m len : ℕ) :=
  (len+1)*(2*cellBits n m + m + bankSize n m) + 2*len*bankSize n m

theorem transfers_eq (n m r len : ℕ) :
    transfers n m r len =
      (len+1)*(1+cellBits n m)*(r*r) + slope n m len*r + fixedCost n m len := by
  unfold transfers mapReads mapWrites queryReads queryWrites readCost writeCost slope fixedCost
  rw [tapeBits_eq]
  ring

theorem transfers_scale (n m len : ℕ) {r d q : ℕ} (h : r ≤ d*q) (pos : 1 ≤ q) :
    transfers n m r len ≤ transfers n m d len * (q*q) := by
  have small : q ≤ q*q := le_mul_of_one_le_right (Nat.zero_le _) pos
  have lin := h.trans (Nat.mul_le_mul_left d small)
  have quad : r*r ≤ d*d*(q*q) := by
    calc
      _ ≤ d*q*(d*q) := Nat.mul_le_mul h h
      _ = _ := by ring
  let c := (len+1)*(1+cellBits n m)
  calc
    _ = c*(r*r) + slope n m len*r + fixedCost n m len := transfers_eq n m r len
    _ ≤ c*(d*d*(q*q)) + slope n m len*(d*(q*q)) + fixedCost n m len*(q*q) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left c quad)
        (Nat.mul_le_mul_left _ lin))
        (le_mul_of_one_le_right (Nat.zero_le _) (pos.trans small))
    _ = _ := by rw [transfers_eq]; unfold c; ring

def budget (n m r len extra : ℕ) := subtotal n m r len extra + transfers n m r len

/-- Collection tests, one copy of the program, gates in the index
walk and every measured transfer, including the first solve. -/
theorem budget_bound {V : Type} [LinearOrder V] [Fintype V]
    (t B : ℕ) (td : NiceTD V) (f : Fin td.introEdges.card ≃ ↥td.introEdges)
    (len extra : ℕ) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let z := generate t B td f
    let D := td.nodeCount
    let b := t+1
    z.tests + budget n m z.steps len extra ≤
      (D + budget n m (D*3) len extra) * 2^(attemptBits b + attemptBits b) := by
  intro m n z D b
  obtain ⟨size,_,previous⟩ := generate_cost t B td f len extra
  have h : z.steps ≤ D*3*2^attemptBits b := by
    rw [Nat.mul_assoc]
    exact size.trans (Nat.mul_le_mul_left _ (writes_power b))
  have extraCost := transfers_scale n m len h (by exact Nat.succ_le_of_lt (by positivity))
  rw [← pow_add] at extraCost
  unfold budget
  rw [← add_assoc,← add_assoc D,add_mul]
  exact Nat.add_le_add previous extraCost

theorem measured_eq {α : Type} {n m r len extra : ℕ} {y : Measured α}
    (h : Costs n m r len extra y) :
    tapeBits n m r + y.out.gates + (y.reads + y.writes) = budget n m r len extra := by
  rw [h.1,h.2.1,h.2.2]
  rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.transfers_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.transfers_scale
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.budget_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.measured_eq
