import MathProofs.DyadicRank.MomentJointBound

/-! Compare the charge coefficient with the original quota.
Only the exceptional degree has a quadratic term. The local
rank assumption below excludes that one neighbourhood. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Finset
open MomentDensity (degree)
open MomentGrid (rankScale)
open MomentLocal (quota)
open MomentShelter (factor)
open MomentTrace (VC)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p d r b c l : ℕ} {N : Input n} {u : Fin n} {f : Fin n → Bool} {o : Order (Fin n)}

theorem ranked (hc : Closed N u f) (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hl : Light (part N u f false) u d)
    (hs : bounded (Sparse.host (part N u f true)) l (depth o) o.vertices)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hd : d ≤ c*r)
    (hb : 3*(degree (part N u f false) u)^2 ≤ b*quota n (Arena.entries N) r p)
    (ha : factor (2^l-1) p ≤ rankScale r p) (M : ℕ) (w : Rows n p) :
    units o N u f M w ≤ (4+3*c+b)*quota n (Arena.entries N) r p := by
  let Q := quota n (Arena.entries N) r p
  have hx : 2*(n+1)+Arena.entries N ≤ 2*Q := by
    have he := Nat.le_mul_of_pos_right (Arena.entries N) hr
    have hv := Nat.le_mul_of_pos_right (n+1) (MomentGrid.scale_pos hr hp)
    unfold Q quota
    omega
  have hy : 3*d*Cache.Slots.Deferred.Direct.arcCount (part N u f false) ≤ 3*c*Q := by
    calc
      _ ≤ 3*(c*r)*Arena.entries N := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hd) (first_arcs N u f)
      _ = 3*c*(Arena.entries N*r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hz : 2^depth o * factor (2^l-1) p ≤ 2*Q :=
    (Nat.mul_le_mul (MomentShore.tree_rows o) ha).trans
      ((show (n+1)*2*rankScale r p = 2*((n+1)*rankScale r p) by ring).le.trans
        (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)))
  refine (estimate hc hu hn hl (right_rank o M w hs)).trans ?_
  exact (Nat.add_le_add (Nat.add_le_add hx (Nat.add_le_add hy hb)) hz).trans_eq (by unfold Q; ring)

theorem light_rank (hr : ∀ x, x ≠ u → (cut (Sparse.host N) (N x).toFinset univ).rank ≤ r)
    (hv : ∀ x, x ≠ u → VC (MomentTrace.rows N (N x).toFinset univ) 1) : Light N u (r+1) := by
  intro x hx
  exact ((MomentTrace.count_vc N _ _ (hr x hx) (hv x hx)).trans
    (MomentTrace.bound_le r 1)).trans_eq (pow_one _)

end DyadicRank.MomentJoint
