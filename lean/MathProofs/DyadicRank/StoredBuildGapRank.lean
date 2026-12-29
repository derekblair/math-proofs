import MathProofs.DyadicRank.StoredBuildGapThreshold

/-! The rank loss suffices for every host. At rank one the
coefficient has no such multiplier. No guard supplies the program. -/
noncomputable section
namespace DyadicRank.StoredBuild
open MomentLocal (quota)
open StoredPhysical (Valid)
variable {n p ρ b C : ℕ} {N : Route.Input n}

theorem quota_ready (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hr : 1 ≤ ρ) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) ρ (depth o) o.vertices)
    (hl : limit n (Arena.entries N) (depth o) p ρ b ≤ quota n (Arena.entries N) ρ p * C)
    (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    Valid N (quota n (Arena.entries N) ρ p * C) q.val (family o N p ρ b q) := by
  obtain ⟨hv,hs,hc,hk⟩ := ready o hn hr hp ha q hq
  exact ⟨hv,hs,hc.trans hl,hk.trans hl⟩

theorem rank_ready (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hr : 1 ≤ ρ) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) ρ (depth o) o.vertices)
    (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    Valid N (quota n (Arena.entries N) ρ p * (rankLoss ρ p * coefficient (depth o) p b))
      q.val (family o N p ρ b q) :=
  quota_ready o hn hr hp ha (scaled_limit _ b (budget_rank n _ hr p)) q hq

theorem rank_one_ready (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hp : 3 ≤ p) (ha : bounded (Sparse.host N) 1 (depth o) o.vertices)
    (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    Valid N (quota n (Arena.entries N) 1 p * coefficient (depth o) p b)
      q.val (family o N p 1 b q) :=
  quota_ready o hn (le_refl 1) hp ha (rank_one_limit _ _ _ _ b) q hq

end DyadicRank.StoredBuild
