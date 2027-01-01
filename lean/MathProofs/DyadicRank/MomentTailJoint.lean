import MathProofs.DyadicRank.MomentTailWidth

/-! Charge one extra bus instead of requiring a nonempty output or
a lower bound on the number of primes. This also covers order zero,
where the modulus accumulator may have a single bit. -/
noncomputable section
namespace DyadicRank.MomentTail
open Cache.Slots.Deferred.Direct (pinEach)
open MomentWidth
open Radix.Joint
variable {b k t B K T H C G D : ℕ}

theorem joint_upper (b k t H C s : ℕ) :
    Radix.Joint.limit b k t H C s ≤
      t*H + sharedPrice b k t + s*(t*C + pinEach b k t) := by
  have hu := Nat.mul_le_mul_left t (Nat.mul_le_mul_left (busWidth b k) (Nat.sub_le s 1))
  unfold Radix.Joint.limit delivery
  refine (Nat.add_le_add_left (Nat.add_le_add_left hu _) _).trans_eq ?_
  unfold sharedPrice pinEach transport ports
  ring

theorem shared_mono (hb : b ≤ B) (hk : k ≤ K) (ht : t ≤ T) :
    sharedPrice b k t ≤ sharedPrice B K T := by
  unfold sharedPrice commonFee seedFee Radix.Joint.productFee Bits.productCost
    Radix.PrimeTape.Shift.units
  gcongr

theorem joint_bound (s : ℕ) (hb : b ≤ B) (hk : k ≤ K) (ht : t ≤ T)
    (hh : H ≤ G) (hc : C ≤ D) :
    Radix.Joint.limit b k t H C s ≤
      T*G + sharedPrice B K T + s*(T*D + pinEach B K T) :=
  (joint_upper b k t H C s).trans
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ht hh) (shared_mono hb hk ht))
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul ht hc) (each_bound hb hk ht))))

end DyadicRank.MomentTail
