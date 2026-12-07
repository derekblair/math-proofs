import Init
import Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace VizingBarrier
theorem coverLower (k t u : Nat) (h : t+u≥k) : k≤t+u := h
theorem outsideAtMostThree (k s : Nat) (hk : 3≤k)
    (h : s*(k+1)≤4*k) : s≤k := by
  by_cases hs : s ≤ 3
  · omega
  · have h4 : 4≤s := by omega
    have hmul : 4*(k+1)≤s*(k+1) := Nat.mul_le_mul_right _ h4
    omega
theorem mixedAtMostTwo (k t o : Nat) (hk : 3≤k)
    (hT : t≤k) (h : o=0 ∨ t=0 ∨ t+o≤2)
    (hout : o≤k) : t+o≤k := by omega
theorem fractionalFeasibility (k : Nat) (hk : 3≤k) : 4≤k+1 := by omega
theorem gammaMix (a b q r : Nat) (h : b=q*a+r) (hr : r≤a) :
    (a-r)*q + r*(q+1)=b := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hr, Nat.mul_comm a q]
  omega
end VizingBarrier
#print axioms VizingBarrier.outsideAtMostThree
#print axioms VizingBarrier.mixedAtMostTwo
