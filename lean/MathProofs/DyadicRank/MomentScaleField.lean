import MathProofs.DyadicRank.MomentScaleQuery

/-! Apply the rank multiplier to the returned field charges. The
rank-one argument on the right belongs to the estimate alone. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Hier
open Sieve (Weight small)
variable {n q r p : ℕ} [Fact q.Prime] {o : Order (Fin n)} {N : Route.Input n}

theorem pathsAt_rank (b M α : ℕ) (hb : q ≤ 2^b) (t : Store (Fin n) (ZMod q) (depth o))
    (ht : Fits r (depth o) t) (hr : 1 ≤ r)
    (he : Holds (Sparse.edge (ZMod q) N) (depth o) o.vertices t)
    (diag : Bool) (ks : List (Weights (Fin n))) (u v : Weight (Fin n))
    (hu : small M u) (hv : small M v) (hk : ∀ ws ∈ ks, ∀ f ∈ ws, small M f)
    (hp : 3 ≤ ks.length) :
    let y := pathsAt b M α o t diag ks u v
    y.1 = (masked diag N ks u v : ZMod q).val ∧
    y.2 ≤ rankScale r ks.length * pathsBound n (depth o) b M α 1 (internal ks) ks.length := by
  obtain ⟨hy,hc⟩ := pathsAt_spec (o := o) b M α hb t ht hr he diag ks u v hu hv hk
  exact ⟨hy,hc.trans (pathsBound_scale _ _ _ _ _ _ hr hp)⟩

theorem injectAt_rank (b M α : ℕ) (hb : q ≤ 2^b) (t : Store (Fin n) (ZMod q) (depth o))
    (ht : Fits r (depth o) t) (hr : 1 ≤ r)
    (he : Holds (Sparse.edge (ZMod q) N) (depth o) o.vertices t)
    (u v : Weight (Fin n)) (ws : Fin p → Weight (Fin n))
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (ws i)) (hp : 3 ≤ p) :
    let y := injectAt b M α o t u v ws
    y.1 = (WordSieve.target N u v ws : ZMod q).val ∧
    y.2 ≤ rankScale r p * injectBound n (depth o) b M α 1 p := by
  obtain ⟨hy,hc⟩ := injectAt_spec (o := o) b M α hb t ht hr he u v ws hu hv hw
  exact ⟨hy,hc.trans (injectBound_scale _ _ _ _ _ hr hp)⟩

end DyadicRank.MomentGrid
