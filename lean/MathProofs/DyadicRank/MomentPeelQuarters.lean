import MathProofs.DyadicRank.MomentPeelBound

/-! In each half, the earlier of its two quarters is
inactive and the next has ranks at most d. Only the residual
needs blank splits at the first two levels. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentTrace (degree)
open Route (Input)
open Sparse (host)
variable {n d h : ℕ} {N : Input n} {vs : List (Fin n)}

def Strip (N : Input n) (d h : ℕ) (vs : List (Fin n)) :=
  bounded (host N) 0 1 vs ∧ bounded (host N) 0 h (left vs) ∧ bounded (host N) d h (right vs)

def Quarters (N : Input n) (d h : ℕ) (vs : List (Fin n)) :=
  bounded (host N) 0 1 vs ∧ Strip N d h (left vs) ∧ Strip N d h (right vs)

theorem strip (k z : ℕ) (hs : Strip N d h vs) :
    Cover N k z (h+1) vs (2^h + tile k z h (2^d-1)) :=
  .fork (junction hs.1) (blank k z hs.2.1) (ranked k z hs.2.2)

theorem quarters (k z : ℕ) (hs : Quarters N d h vs) :
    Cover N k z (h+2) vs (2^(h+1)*(1+(z*(2^d-1)+1)^degree k)) := by
  have he : 2^(h+1)*(1+(z*(2^d-1)+1)^degree k) =
      (2^h + tile k z h (2^d-1)) + (2^h + tile k z h (2^d-1)) := by
    rw [pow_succ 2 h,tile]
    ring
  rw [he]
  exact .fork (junction hs.1) (strip k z hs.2.1) (strip k z hs.2.2)

theorem quarter_cost (z a : ℕ) (hs : Quarters N 1 h vs) {H : ℕ}
    (hd : H = h+2) (hn : 2^H = n) (ha : 1+(z+1)^14 = 2*a) :
    Cover N 5 z H vs (n*a) := by
  have he : 1+(z*(2^1-1)+1)^degree 5 = 2*a := by
    rw [show 2^1-1 = (1:ℕ) by decide,Nat.mul_one,show degree 5 = 14 by decide,ha]
  have ht := quarters 5 z hs
  rw [he,← Nat.mul_assoc,← pow_succ,← hd,hn] at ht
  exact ht

end DyadicRank.MomentPeel
