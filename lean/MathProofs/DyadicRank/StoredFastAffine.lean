import MathProofs.DyadicRank.StoredFastProfile
import MathProofs.DyadicRank.StoredBatchPrice

/-! Collect the stated allowance at the chosen widths. Screening
appears once in the fixed charge. The reserved final record also
belongs to that charge, leaving one record per instruction. -/
noncomputable section
namespace DyadicRank.StoredFast
open Radix
open StoredRam (address width registers common each perGate perSite)
open StoredBatch.Packed (perRecord lastAccess surcharge_eq)
open WordSieve (bound)

def oddFixed (σ : PrimeTable.Screening) (D n M p L : ℕ) :=
  let B := bound n M p
  let b := oddBits D B
  let t := requests B
  StoredBatch.fixed σ D b (oddWide D B) t (address n p L) (width L) +
    t*(perRecord n p b L + lastAccess n p b L)

def oddGate (D n M p L : ℕ) :=
  let B := bound n M p
  let b := oddBits D B
  let t := requests B
  perGate b t (address n p L) (width L) + t*perRecord n p b L

def oddSite (D n M p L : ℕ) :=
  let B := bound n M p
  perSite (oddBits D B) (oddWide D B) (requests B) (address n p L) M

def oddSlack (D n M p : ℕ) :=
  let B := bound n M p
  requests B * (Joint.busWidth (oddBits D B) (oddWide D B) * min ((2+p)*n) 1)

set_option maxHeartbeats 1800000 in
theorem affine_eq (σ : PrimeTable.Screening) (D n M p L : ℕ) :
    oddLimit σ D n M p L + oddSlack D n M p =
      oddFixed σ D n M p L + L*oddGate D n M p L + (2+p)*n*oddSite D n M p L := by
  have hs (x y z t u s : ℕ) :
      x+(y+(z+t*(u*(s-1)))) + t*(u*min s 1) = x+(y+(z+t*(u*s))) := by
    rw [Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,← Nat.mul_add,← Nat.mul_add,
      show s-1+min s 1 = s by omega]
  dsimp only [oddLimit,oddSlack,Joint.limit,Joint.delivery]
  rw [hs]
  simp only [oddFixed,oddGate,oddSite,Joint.transport,Joint.ports,common,StoredRam.fee_eq,
    each,registers,surcharge_eq,StoredBatch.fixed,perGate,perSite]
  ring

def oddRate (D n M p Q C : ℕ) :=
  C*oddGate D n M p (Q*C) + (2+p)*oddSite D n M p (Q*C)

theorem price_eq (σ : PrimeTable.Screening) (D n M p Q C : ℕ) (hQ : n ≤ Q) :
    oddLimit σ D n M p (Q*C) + oddSlack D n M p + (2+p)*(Q-n)*oddSite D n M p (Q*C) =
      oddFixed σ D n M p (Q*C) + Q*oddRate D n M p Q C := by
  rw [affine_eq,oddRate,Nat.add_assoc,← Nat.add_mul,← Nat.mul_add,Nat.add_sub_of_le hQ]
  ring

theorem price_bound (σ : PrimeTable.Screening) (D n M p Q C : ℕ) (hQ : n ≤ Q) :
    oddLimit σ D n M p (Q*C) ≤ oddFixed σ D n M p (Q*C) + Q*oddRate D n M p Q C := by
  rw [← price_eq σ D n M p Q C hQ]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

end DyadicRank.StoredFast
