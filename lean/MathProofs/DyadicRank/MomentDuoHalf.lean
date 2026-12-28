import MathProofs.DyadicRank.MomentDuoStair
import MathProofs.DyadicRank.MomentShelterHalf

/-! Charge only the padded leaves in the inactive half. At a
power-of-two order this replaces a full copy of the alphabet
factor by its average with one. -/
noncomputable section
namespace DyadicRank.MomentDuo
open MomentLocal (reduced)
open MomentTrace (degree)
open MomentShelter (factor)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p d M r : ℕ} {N : Input n} {o : Order (Fin n)}

theorem sharpen (hn : ∀ x, x ∉ N x) (h : Separate o N d) (M : ℕ) (w : Rows n p) :
    units o N M w ≤ 3*n+2+3*Arena.entries N+2^(depth o-1)*(1+factor (2^d-1) p) :=
  combine hn h M w ((MomentShelter.units_root o _ M w).trans
    (Nat.add_le_add_left (MomentShelter.half_rank o M w h.1 h.2.2.2) _))

theorem sharpen_live (hn : ∀ x, x ∉ N x) (h : Separate o N d) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (hv : Live o N w) :
    units o N M w ≤ 3*n+2+3*Arena.entries N+2^(depth o-1)*(1+(2*(2^d-1)+1)^degree (2+p)) := by
  refine combine hn h M w ((MomentShelter.units_root o (half o N true) M w).trans ?_)
  rw [unchanged h hw hv]
  exact Nat.add_le_add_left (MomentShelter.half_original o p h.1 h.2.2.2) _

theorem stair_half {w : Rows n 3} (hn : ∀ x, x ∉ N x) (h : Separate o N 1) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hr : 512 ≤ r) (he : n*(6*r^3+1) ≤ Arena.entries N)
    (hd : 2^depth o = n) (hs : 2 ≤ n) (s : Cells) :
    Priced o N M w s (Arena.entries N*r) := by
  have hh : 1 ≤ depth o := by
    by_contra! he'
    rw [show depth o = 0 by omega,pow_zero] at hd
    omega
  have ht : 2^(depth o-1)*2 = n := by rw [← pow_succ,Nat.sub_add_cancel hh,hd]
  have hu := sharpen hn h M w
  have hx : 1+factor (2^1-1) 3 = 2*339111536425 := by decide
  rw [hx,← Nat.mul_assoc (2^(depth o-1)),ht] at hu
  exact priced hn hm hw (by decide)
    (hu.trans (pay (by omega) (by decide : 3 ≤ 512) hr he (by decide))) s

end DyadicRank.MomentDuo
