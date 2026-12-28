import MathProofs.DyadicRank.StoredRamAffine

/-! At the widths set by the host and the program bound, the affine
envelope exceeds the stated allowance by precisely one bus hop per
prime for a nonempty profile and by zero otherwise. -/
noncomputable section
namespace DyadicRank.StoredBatch
open Radix
open StoredJet (divisor)
open StoredRam (registers address width common each setup perGate perSite)
open WordSieve (bits wide bound)
variable {n : ℕ}

def fixed (σ : PrimeTable.Screening) (D b k t a W : ℕ) :=
  (σ.run D t).2+t*setup b a W+t*Joint.commonFee b k+PrimeTape.Shift.units b 0 t+k+t*(2*k)

set_option maxHeartbeats 1200000 in
theorem affine_eq (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p L : ℕ) :
    let b := bits n M p
    let k := wide n M p
    let t := requests (bound n M p)
    let a := address n p L
    let W := width L
    let s := (2+p)*n
    StoredRam.limit σ o N M p L + t*(Joint.busWidth b k * min s 1) =
      fixed σ (divisor o N) b k t a W + L*perGate b t a W + s*perSite b k t a M := by
  let b := bits n M p
  let k := wide n M p
  let t := requests (bound n M p)
  let s := (2+p)*n
  have he : t*(Joint.busWidth b k * (s-1)) + t*(Joint.busWidth b k * min s 1) =
      t*(Joint.busWidth b k * s) := by
    rw [← Nat.mul_add,← Nat.mul_add,show s-1+min s 1 = s by omega]
  have hs (x y z : ℕ) :
      x+(y+(z+t*(Joint.busWidth b k * (s-1)))) + t*(Joint.busWidth b k * min s 1) =
        x+(y+(z+t*(Joint.busWidth b k * s))) := by
    rw [Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,he]
  dsimp only [StoredRam.limit,StoredRam.budget,Joint.limit,Joint.delivery]
  rw [hs]
  simp only [Joint.transport,Joint.ports,common,StoredRam.fee_eq,each,registers,
    fixed,perGate,perSite,s,t,k,b]
  ring

theorem affine (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p L : ℕ) :
    let b := bits n M p
    let k := wide n M p
    let t := requests (bound n M p)
    let a := address n p L
    let W := width L
    StoredRam.limit σ o N M p L ≤
      fixed σ (divisor o N) b k t a W + L*perGate b t a W + (2+p)*n*perSite b k t a M :=
  (Nat.le_add_right _ _).trans_eq (affine_eq σ o N M p L)

end DyadicRank.StoredBatch
