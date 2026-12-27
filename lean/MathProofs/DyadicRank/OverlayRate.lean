import MathProofs.DyadicRank.OverlayLoop
import MathProofs.DyadicRank.PrimeSpace

/-! Unit-weight comparison of the routed transport schedule with
the CRT arithmetic. This also charges the b+1 delivered bits per
prime. Fixed wiring, fan-out and physical storage remain separate. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Overlay
open Cache.Slots.Deferred

def units (b k t : ℕ) :=
  let c := routeCost k t
  c.mux+c.columns+c.bits+c.tests+c.flips+t*(b+1)

theorem units_eq (b k t : ℕ) :
    units b k t = t*(12*k*cursorWidth k+20*k+3*cursorWidth k+b+3) +
      (4*k*cursorWidth k+9*k+cursorWidth k+2) := by
  unfold units routeCost
  ring

theorem fee_lower (b k : ℕ) : 16*(b*k)+15*k ≤ Radix.fee b k := by
  unfold Radix.fee digitCost
  rw [show 4*(b+1)*k = 4*(b*k+k) by ring,show 2*k*(b+1) = 2*(b*k+k) by ring,
    show 2*k*b = 2*(b*k) by ring]
  omega

theorem units_le (b k t : ℕ) (hk : 0 < k) (ha : cursorWidth k ≤ 2*b) :
    units b k t ≤ (2*t+1)*Radix.fee b k := by
  have hl : cursorWidth k ≤ k := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := k))
  have hm : k*cursorWidth k ≤ 2*(b*k) :=
    (Nat.mul_le_mul_left k ha).trans_eq (by ring)
  have hb : b ≤ b*k := Nat.le_mul_of_pos_right _ hk
  have hf := fee_lower b k
  have hp : 12*k*cursorWidth k+20*k+3*cursorWidth k+b+3 ≤ 2*Radix.fee b k := by
    rw [Nat.mul_assoc 12]
    omega
  have hi : 4*k*cursorWidth k+9*k+cursorWidth k+2 ≤ Radix.fee b k := by
    rw [Nat.mul_assoc 4]
    omega
  rw [units_eq]
  exact (Nat.add_le_add (Nat.mul_le_mul_left t hp) hi).trans_eq (by ring)

/-- The parameters supplied by the signed solver bound the number
of variable shift stages by twice the prime width. -/
theorem levels_le (n M p : ℕ) :
    cursorWidth (WordSieve.wide n M p) ≤ 2*WordSieve.bits n M p := by
  let b := WordSieve.bits n M p
  let m := WordSieve.rounds n M p
  obtain ⟨hm,ht⟩ := Cache.Slots.Deferred.Direct.round_capacity n M p
  have hp : b+1 ≤ 2^b := Nat.lt_two_pow_self
  change Nat.clog 2 (b*m+1+1) ≤ 2*b
  apply Nat.clog_le_of_le_pow
  rw [two_mul,pow_add]
  have hs : 0 < m := hm
  have he : b*m+1+1 ≤ (b+1)*(m+1) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  exact he.trans (Nat.mul_le_mul hp ht)

theorem priced (n M p t : ℕ) :
    let b := WordSieve.bits n M p
    let k := WordSieve.wide n M p
    units b k t ≤ (2*t+1)*Radix.fee b k :=
  units_le _ _ _ (Nat.succ_pos _) (levels_le n M p)

end DyadicRank.Radix.PrimeTape.Overlay
