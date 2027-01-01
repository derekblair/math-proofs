import MathProofs.DyadicRank.StoredLayerBuilder
import MathProofs.DyadicRank.StoredLayerCalls
import MathProofs.DyadicRank.StoredChoiceMachine

/-! Reserve the field wiring at every leaf, even if a caller
reuses the same callee. Rounding the common share down keeps
the total proportional to the full program bound. -/
noncomputable section
namespace DyadicRank.StoredLayer
open Batch (bits)
open StoredChoice (Rates bill bill_eq)
open StoredJet (Program)
variable {m p L : ℕ}

def share (p L : ℕ) := L/p.factorial

def provision (p L : ℕ) :=
  let J := share p L
  5*J*(2*bits J+7)

def withField (ρ : Rates) (p L : ℕ) : Rates :=
  ⟨ρ.tick,ρ.access,ρ.leaf+provision p L⟩

theorem provision_le (p L : ℕ) :
    p.factorial*provision p L ≤ 5*L*(2*bits (share p L)+7) := by
  have h : share p L*p.factorial ≤ L := Nat.div_mul_le_self _ _
  calc
    _ = 5*(share p L*p.factorial)*(2*bits (share p L)+7) := by unfold provision; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 h)

theorem bill_le (ρ : Rates) (p L : ℕ) :
    bill (withField ρ p L) p ≤ bill ρ p + 5*L*(2*bits (share p L)+7) := by
  have he : bill (withField ρ p L) p = bill ρ p + p.factorial*provision p L := by
    rw [bill_eq,bill_eq]
    dsimp only [withField]
    ring
  exact he.trans_le (Nat.add_le_add_left (provision_le p L) _)

theorem leaf_le (ρ : Rates) {P : Program m p} {c : ℕ}
    (h : footprint P ≤ share p L) (hc : c ≤ 5*P.k*flowRate P.k) :
    ρ.leaf+c ≤ (withField ρ p L).leaf := by
  have hk : P.k+1 ≤ share p L := by unfold footprint at h; omega
  have hw : flowRate P.k ≤ 2*bits (share p L)+7 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Batch.bits_mono hk)) 7
  exact Nat.add_le_add_left (hc.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 5 ((Nat.le_succ _).trans hk)) hw)) _

end DyadicRank.StoredLayer
