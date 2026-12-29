import MathProofs.DyadicRank.StoredBuildRoot
import MathProofs.DyadicRank.StoredCutBudget

/-! Separate the row charge and the smaller volume at each split.
The local room test does not change the generated code. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Route (Input)
open StoredCut (unit price price_total grow multiplier stretch room budget)
variable {n p r b Q : ℕ} {N : Input n}

def rowRate (d p b : ℕ) := 4*d*p*(d+2)*unit (6*b+1) (grow p 2)
def leafRate (d p b : ℕ) := rowRate d p b + stretch d p*(4*p+10)
def coefficient (d p b : ℕ) := (4*leafRate d p b+1)*multiplier p
def limit (n e d p r b : ℕ) := budget n e r p * coefficient d p b

theorem limit_eq (n e d p r b : ℕ) :
    limit n e d p r b = budget n e r p * coefficient d p b := rfl

theorem rows_le (d : ℕ) (h : (n+2*Arena.entries N)*r ≤ 2*Q) :
    2*d*(∑ x, price N (6*b+1) (grow p 2) x)*(p*((d+2)*r)) ≤ Q*rowRate d p b := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (price_total N _ _))).trans ?_
  calc
    _ = (n+2*Arena.entries N)*r*(2*d*p*(d+2)*unit (6*b+1) (grow p 2)) := by ring
    _ ≤ 2*Q*(2*d*p*(d+2)*unit (6*b+1) (grow p 2)) := Nat.mul_le_mul_right _ h
    _ = _ := by unfold rowRate; ring

theorem local_bound (o : Order (Fin n)) (hr : 1 ≤ r)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (hc : room o N p r Q) :
    allowance o N p b ≤ Q*leafRate (depth o) p b := by
  have hd : 0+(depth o+1)*r+1 ≤ (depth o+2)*r := by rw [Nat.succ_mul (depth o+1)]; omega
  have hx := StoredCut.spend_bound (p := p) (price N (6*b+1) (grow p 2)) _ _ o.nodup ha hd
  rw [o.covers] at hx
  exact hx.trans ((Nat.add_le_add (rows_le _ hc.1) (Nat.mul_le_mul_right _ hc.2)).trans_eq
    (by unfold leafRate; ring))

theorem cost_bound (o : Order (Fin n)) (hr : 1 ≤ r)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (hc : room o N p r Q)
    (hu : 1 ≤ Q) : (4*allowance o N p b+1)*multiplier p ≤ Q*coefficient (depth o) p b := by
  refine (Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.mul_le_mul_left 4 (local_bound (b := b) o hr ha hc)) hu)).trans_eq ?_
  unfold coefficient
  ring

end DyadicRank.StoredBuild
