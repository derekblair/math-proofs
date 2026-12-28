import MathProofs.DyadicRank.MomentJoint
import MathProofs.DyadicRank.MomentDensityRows

/-! A single exceptional neighbourhood may use any number of
labels. Its charge depends only on its own distinct degree. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Finset
open Cache.Slots.Deferred.Direct (arcCount arcCount_le)
open MomentDensity (degree)
open MomentDuo (batchSize)
open MomentTrace (rows)
open MomentTwin (Undirected)
open Route (Input)
variable {n d : ℕ} {N : Input n} {u : Fin n} {f : Fin n → Bool}

def Light (N : Input n) (u : Fin n) (d : ℕ) :=
  ∀ x, x ≠ u → (rows N (N x).toFinset univ).card ≤ d

theorem exception (hu : Undirected N) (hn : ∀ x, x ∉ N x) (u : Fin n) :
    batchSize N u ≤ 3*(degree N u)^2 := by
  have hh : (rows N (N u).toFinset univ).card ≤ degree N u := card_image_le
  exact (MomentDensity.local_bound hu hn hh).trans_eq (by ring)

theorem records (hu : Undirected N) (hn : ∀ x, x ∉ N x) (hl : Light N u d) :
    MomentFive.records N ≤ 3*d*arcCount N + 3*(degree N u)^2 := by
  have h (x : Fin n) :
      batchSize N x ≤ 3*d*degree N x + (if x = u then 3*(degree N u)^2 else 0) := by
    by_cases hx : x = u
    · subst x
      rw [ite_eq_left rfl]
      exact (exception hu hn u).trans (Nat.le_add_left _ _)
    · rw [ite_eq_right hx,Nat.add_zero]
      exact MomentDensity.local_bound hu hn (hl x hx)
  change (∑ x, batchSize N x) ≤ 3*d*(∑ x, degree N x) + 3*(degree N u)^2
  refine (sum_le_sum (s := univ) (fun x _ => h x)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum]
  simp

theorem first_arcs (N : Input n) (u : Fin n) (f : Fin n → Bool) :
    arcCount (part N u f false) ≤ Arena.entries N :=
  (arcCount_le _).trans ((Nat.le_add_right _ _).trans_eq (entries N u f))

theorem first (hc : Closed N u f) (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hl : Light (part N u f false) u d) :
    MomentFive.records (part N u f false) ≤ 3*d*Arena.entries N + 3*n^2 := by
  have ht : degree (part N u f false) u ≤ n :=
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  refine (records (undirected hc hu false) (loopless hn u f false) hl).trans ?_
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (first_arcs N u f))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))

end DyadicRank.MomentJoint
