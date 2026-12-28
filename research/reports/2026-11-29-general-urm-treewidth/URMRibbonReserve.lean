import URMRibbonTraffic
import URMHeadFormula

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open HeadTape (offers)

/-- Additional allowances. Keep all previous gates, access fees,
switches and arithmetic charges in the old invoice. -/
def reserve (n m r : ℕ) := 64*(readCost n m r+writeCost n m r+r+2)

def debit {n m : ℕ} (p : Played n m) :=
  64*(p.out.result.reads+p.out.result.writes+p.count+2)

theorem debit_eq (n m r : ℕ) (t b : List Bool) :
    debit (play n m (kit n m r) t b) = reserve n m r := by
  obtain ⟨a,c⟩ := traffic n m r t b
  simp only [debit,play_eq,a,c,reserve]

theorem offers_le (n m r : ℕ) :
    r*m ≤ offers m r ∧ offers m r ≤ readCost n m r := by
  have a : m ≤ bankSize n m :=
    le_mul_of_one_le_right (Nat.zero_le _) (by omega : 1 ≤ 2+(n+1))
  have b : r*r ≤ r*r*cellBits n m :=
    le_mul_of_one_le_right (Nat.zero_le _) (by unfold cellBits; omega)
  have c := Nat.mul_le_mul_left (3*r+1) a
  have e := Nat.mul_le_mul_right m (show r ≤ 3*r+1 by omega)
  unfold offers readCost
  omega

/-- Seven fields per block and three in the terminal pin. Each
offer takes one more field. There are five sweeps per block,
two terminal sweeps and one program rewind. -/
def loopBudget (n m r : ℕ) :=
  let a := readCost n m r
  let w := writeCost n m r
  let o := offers m r
  17*a+2*(7*r+3+o)+2*a+6*o+(5*r+2)+(5*a+(5*r+3))+
    11*r+(18*(r*m)+3*r)+(5*r+1)+(12*w+2*(r+1))+(3*w+1)

theorem budget_le (n m r : ℕ) : loopBudget n m r ≤ reserve n m r := by
  obtain ⟨a,b⟩ := offers_le n m r
  simp only [loopBudget,reserve]
  omega

theorem bank_le (h : ℕ) :
    17*h+2+2*h+(5*h+1)+(3*h+1) ≤ 64*(h+1) := by omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.debit_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.offers_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.budget_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.bank_le
