import MathProofs.DyadicRank.StoredNetFront

/-! The radius and the number of requests remain those of the
original host. Only the preparation uses the doubled order. -/
noncomputable section
namespace DyadicRank.StoredNet
open Radix
open MomentLocal (quota)
open Route (Input)
variable {n p r : ℕ} {N : Input n}

def bill (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n)
    (p u v w : ℕ) :=
  let x := if hn : 0 < n then
    front σ B (StoredPad.order o) (StoredPad.hostList N ⟨0,hn⟩) p u v else 0
  x + (rounds σ B o N p w).sum

def reserve (n e d p Q B u v w : ℕ) :=
  let b := StoredFast.oddBits 2 B
  setup (n+n) (e+2*n) (d+1) p (4*Q) B u v +
    requests B*(Q*coefficient n p b*w + relocation n p b Q)

theorem bill_bound (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (u v w : ℕ) :
    bill σ B o N p u v w ≤
      reserve n (Arena.entries N) (depth o) p (quota n (Arena.entries N) r p) B u v w := by
  unfold bill reserve
  refine Nat.add_le_add ?_ (rounds_bound σ B o hn hr hp ha w)
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    rw [dite_eq_left h]
    refine (front_bound σ B (StoredPad.order o) hr hp (StoredPad.rank_bound o a hr ha) u v).trans ?_
    have hl := StoredPad.quota_le N a hr hp
    rw [StoredPad.entries_eq] at hl
    rw [StoredPad.entries_eq,StoredPad.depth_order o h]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _
  · rw [dite_eq_right h]
    exact Nat.zero_le _

end DyadicRank.StoredNet
