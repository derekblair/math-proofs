import MathProofs.DyadicRank.MomentPinFees

/-! An affine rank-dependent charge at the public round bound.
A run on no coordinates must be bypassed for this accounting. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse
open MomentGrid (rankScale)
variable {s z : ℕ}

def pinSetup (n A α e r M p t : ℕ) :=
  let b := WordSieve.bits n M p
  let O := openingRow n b (word n e) (ramWidth n (height n) α)
  let S := screenRow n (height n * perRow (Fin n)) (WordSieve.rounds n M p)
  e*r*entryRate n (word n e) + (n+1)*rankScale r p * (hostRow n A α e r M p + S + t*O) +
    pinCommon b (WordSieve.wide n M p) t

def pinPrice (n α r M p t : ℕ) :=
  let b := WordSieve.bits n M p
  let C := inputTraffic 1 b M p (ramWidth n (height n) α) +
    MomentGrid.injectRow n (height n) b M α p
  (n+1)*rankScale r p * (t*C) + pinEach b (WordSieve.wide n M p) t

theorem pinsFast_split (n A α e r M p : ℕ) (hs : 0 < s) :
    let q := Radix.requests (WordSieve.bound n M p)
    pinsFast n A α e r M p s = pinSetup n A α e r M p q + s*pinPrice n α r M p q := by
  have hk := (Radix.PrimeTape.Shift.parameters n M p).2.1
  dsimp only [pinsFast,pinSetup,pinPrice]
  rw [joint_affine _ _ _ hk hs]
  ring

theorem pinsFast_affine (n A α e r M p : ℕ) (hs : 0 < s) (hz : s ≤ z) :
    let t := WordSieve.rounds n M p
    pinsFast n A α e r M p s ≤ pinSetup n A α e r M p t + z*pinPrice n α r M p t := by
  have ht := WordSieve.rounds_le n M p
  have hc := pinCommon_mono (WordSieve.bits n M p) (WordSieve.wide n M p) ht
  have hv := pinEach_mono (WordSieve.bits n M p) (WordSieve.wide n M p) ht
  intro t
  rw [pinsFast_split n A α e r M p hs]
  dsimp only [pinSetup,pinPrice,t]
  refine Nat.add_le_add (Nat.add_le_add ?_ hc) (Nat.mul_le_mul hz (Nat.add_le_add ?_ hv))
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)) _
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)

end DyadicRank.Cache.Slots.Deferred.Direct
