import MathProofs.DyadicRank.MomentJointBound
import MathProofs.DyadicRank.MomentDensityHub

/-! Numerical comparison for the connected example. The shared
vertex may have linear degree. The left row and right sibling
conditions concern the two actual restrictions. -/
noncomputable section
namespace DyadicRank.MomentJoint
open MomentShelter (factor)
open MomentTwin (Undirected)
open Route (Input)
open Sieve Sieve.Pinned
variable {n r e M : ℕ} {N : Input n} {u : Fin n} {f : Fin n → Bool}
  {o : Order (Fin n)} {w : Rows n 3}

theorem shared_cost (hs : n ≤ 32*r^4) (he : n*(7*r^3) ≤ e) :
    3*n^2 ≤ 14*(e*r) := by
  calc
    _ = 3*n*n := by ring
    _ ≤ 3*n*(32*r^4) := Nat.mul_le_mul_left _ hs
    _ = 96*(n*r^4) := by ring
    _ ≤ 98*(n*r^4) := Nat.mul_le_mul_right _ (by decide)
    _ = 14*(n*(7*r^3)*r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)

theorem right_cost (o : Order (Fin n)) (hz : 1 ≤ n) (hr : 2^20 ≤ r) (he : n*(7*r^3) ≤ e) :
    2^depth o * factor (2^2-1) 3 ≤ e := by
  have hf : factor (2^2-1) 3 ≤ r^3 :=
    (show factor (2^2-1) 3 ≤ (2^20)^3 by decide).trans (Nat.pow_le_pow_left hr 3)
  have ht : 2^depth o ≤ n*7 := (MomentShore.tree_rows o).trans (by omega)
  exact (Nat.mul_le_mul ht hf).trans ((Nat.mul_assoc _ _ _).le.trans he)

theorem stair (hc : Closed N u f) (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hl : Light (part N u f false) u 3)
    (hb : bounded (Sparse.host (part N u f true)) 2 (depth o) o.vertices)
    (hr : 2^20 ≤ r) (hs : n ≤ 32*r^4) (he : n*(7*r^3) ≤ Arena.entries N)
    (M : ℕ) (w : Rows n 3) :
    units o N u f M w ≤ 15*(Arena.entries N*r) := by
  have hz : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt u.isLt)
  have hr' : 0 < r := by omega
  have hx : n ≤ Arena.entries N :=
    (Nat.le_mul_of_pos_right n (by positivity : 0 < 7*r^3)).trans he
  have hy := Nat.mul_le_mul_left (Arena.entries N) (show 15 ≤ r by omega)
  have ha := shared_cost hs he
  have ht := right_cost o hz hr he
  refine (two_sides hc hu hn hl hb M w).trans ?_
  omega

theorem bypass (hj : MomentDensity.Joined N) (hw : ∀ j, small M (w j))
    (hg : MomentDuo.Large o N M w r) (he : Arena.entries N ≤ 8*n*r^3)
    (h : units o N u f M w ≤ 15*(Arena.entries N*r)) :
    r*units o N u f M w < 4*MomentDensity.request o N M w := by
  have hs : r*units o N u f M w ≤ 120*(n*r^5) := by
    refine (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left 15
      (Nat.mul_le_mul_right r he)))).trans_eq ?_
    ring
  obtain ⟨hl,ha,hb,hu,hi⟩ := hg
  have ht := MomentFive.forced o N hw ha hb hu hi
  rw [Nat.mul_assoc 16] at hl
  rw [(MomentDensity.unchanged o M w hj).2]
  omega

end DyadicRank.MomentJoint
