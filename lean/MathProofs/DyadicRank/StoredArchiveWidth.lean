import MathProofs.DyadicRank.StoredArchiveDouble

/-! Explicit logarithmic width. The directory stores absolute bit
addresses, so a bound on vertex identifiers alone is insufficient. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Batch (bits bits_le lt_two_pow)

def width (u : ℕ) := 2*(6+bits u)

theorem width_bounds (u : ℕ) (hu : 1 ≤ u) :
    width u ≤ 14*u ∧ 4096*(u*u) ≤ 2^width u := by
  have h : bits u ≤ u := bits_le Nat.lt_two_pow_self
  have h' := (lt_two_pow u).le
  refine ⟨by unfold width; omega,?_⟩
  rw [width,Nat.mul_comm 2,pow_mul,pow_add,sq]
  exact (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul h' h')).trans_eq (by ring)

theorem fits (n e base q : ℕ) :
    Fits (plan n e base (width (n+e+base+q+1))) q := by
  let u := n+e+base+q+1
  have hu : 1 ≤ u := by unfold u; omega
  obtain ⟨hw,hb⟩ := width_bounds u hu
  have hh := Nat.le_mul_of_pos_right u hu
  have hn := Nat.mul_le_mul (show n+n ≤ 2*u by unfold u; omega)
    (show n+n ≤ 2*u by unfold u; omega)
  have hd := Nat.mul_le_mul hw (show 30*n+6*e ≤ 30*u by unfold u; omega)
  rw [show 2*u*(2*u) = 4*(u*u) by ring] at hn
  rw [show 14*u*(30*u) = 420*(u*u) by ring] at hd
  change Fits (plan n e base (width u)) q
  constructor
  · change 0 < width u
    unfold width
    omega
  · change n+n < 2^width u
    have : n ≤ u := by unfold u; omega
    omega
  · change e+2*n < 2^width u
    have : e+2*n ≤ 2*u := by unfold u; omega
    omega
  · change q ≤ 2^width u
    have : q ≤ u := by unfold u; omega
    omega
  · change (n+n)*(n+n) ≤ 2^width u
    omega
  · rw [plan_dir]
    change base+width u*(30*n+6*e) ≤ 2^width u
    have : base ≤ u := by unfold u; omega
    omega

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
