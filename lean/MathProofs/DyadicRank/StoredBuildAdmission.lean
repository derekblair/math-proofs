import MathProofs.DyadicRank.StoredBuildSchedule
import MathProofs.DyadicRank.StoredBuildGapRank

/-! Two ways to certify the same family of cached programs.
The first keeps the local mass condition. The second uses only
the uniform rank estimate, with the indicated rank loss. -/
noncomputable section
namespace DyadicRank.StoredBuild
open MomentLocal (quota quota_base)
open StoredCut (mass stretch room_fast)
variable {n p r b : ℕ} {N : Route.Input n}

theorem admit_mass (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (h : mass o N p ≤ quota n (Arena.entries N) r p*stretch (depth o) p) :
    Admitted o N p b (quota n (Arena.entries N) r p * coefficient (depth o) p b) := by
  unfold Admitted
  rw [cached_eq o N p r b]
  exact local_ready o hn hr ha (room_fast o hr hp h)
    ((Nat.succ_pos n).trans_le (quota_base n _ hr hp).1)

theorem admit_rank (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices) :
    Admitted o N p b (quota n (Arena.entries N) r p * (rankLoss r p * coefficient (depth o) p b)) := by
  unfold Admitted
  rw [cached_eq o N p r b]
  exact rank_ready o hn hr hp ha

theorem admit_one (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hp : 3 ≤ p) (ha : bounded (Sparse.host N) 1 (depth o) o.vertices) :
    Admitted o N p b (quota n (Arena.entries N) 1 p * coefficient (depth o) p b) := by
  simpa only [rankLoss_one,one_mul] using admit_rank (b := b) o hn (le_refl 1) hp ha

end DyadicRank.StoredBuild
