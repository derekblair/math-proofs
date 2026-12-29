import MathProofs.DyadicRank.StoredPhysicalSweep

/-! Uniform register numbering rates at the same length and space
limit. This leaves both register and tape contents out of the bound. -/
noncomputable section
namespace DyadicRank.StoredPhysical
open StoredRam (address registers)
open StoredNumber (Reg width labelFee startup)
open StoredBias (addressCost indexCost)
variable {n p k L : ℕ}

def label (n p L : ℕ) := addressCost n p + address n p L + 1

def reset (n p L : ℕ) := registers n p L * (5*address n p L+3+indexCost n p)

theorem rates (n p : ℕ) (hk : k+1 ≤ L) :
    labelFee n p k ≤ label n p L ∧ startup n p k ≤ reset n p L := by
  have hc : Fintype.card (Reg n p k) ≤ registers n p L := by
    rw [StoredNumber.card,registers]
    exact Nat.add_le_add_left hk _
  have ha : width n p k ≤ address n p L := Nat.clog_mono_right 2 hc
  constructor
  · unfold labelFee label
    omega
  · unfold startup reset
    apply Nat.mul_le_mul hc
    dsimp only [StoredNumber.backFee,StoredNumber.hotFee]
    omega

def writing (n p L : ℕ) := L*(3*label n p L)

def calls (n p L t : ℕ) := t*(reset n p L+(2+p)*n*label n p L)

theorem once (n p L t : ℕ) :
    t*(StoredOnce.eachRead n p L+reset n p L) +
        t*((2+p)*n)*label n p L + (StoredOnce.first n p L+writing n p L) =
      StoredOnce.extra n p L t + writing n p L + calls n p L t := by
  unfold StoredOnce.extra calls
  ring

end DyadicRank.StoredPhysical
