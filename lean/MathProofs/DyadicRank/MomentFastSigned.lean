import MathProofs.DyadicRank.MomentFastBudget
import MathProofs.DyadicRank.MomentScaleSigned

/-! Apply the factored charge to the signed results. The field
coefficients use the original depth, widths and pattern arity. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve
variable {n r p : ℕ}

def injectionFast (n A α e r M p : ℕ) :=
  fastBudget n A α e r M p p
    (MomentGrid.injectRow n (height n) (WordSieve.bits n M p) M α p)

theorem injectRankLimit_rows (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    injectRankLimit PrimeTable.framedTree A α o N r M p ≤
      injectionFast n A α (Arena.entries N) r M p := by
  unfold injectRankLimit
  rw [depth_eq]
  exact rankBudget_rows A α o N M p hr hp
    (MomentGrid.inject_rows n (height n) (WordSieve.bits n M p) M α p rfl)

theorem runPaths_fast (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Weight (Fin n))
    (hu : small M u) (hz : small M z) (hk : ∀ ws ∈ ks, ∀ f ∈ ws, small M f)
    (hp : 3 ≤ ks.length) :
    let m := internal ks
    let t := runPaths PrimeTable.framedTree A α o N diag M ks u z
    t.1 = masked diag N ks u z ∧
    t.2 ≤ fastBudget n A α (Arena.entries N) r M m ks.length
      (MomentGrid.pathsRow n (height n) (WordSieve.bits n M m) M α m ks.length) := by
  obtain ⟨he,hc⟩ := runPaths_rank PrimeTable.framedTree A α o N hr hr' diag M ks u z hu hz hk hp
  let m := internal ks
  rw [depth_eq] at hc
  exact ⟨he,hc.trans (rankBudget_rows A α o N M m hr' hp
    (MomentGrid.paths_rows n (height n) (WordSieve.bits n M m) M α m ks.length rfl))⟩

theorem runInject_fast (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n))
    (hm : 1 ≤ M) (hu : small M u) (hz : small M z) (hw : ∀ i, small M (w i)) (hp : 3 ≤ p) :
    let t := runInject PrimeTable.framedTree A α o N M u z w
    t.1 = labeled o N 0 M u z w ∧ t.2 ≤ injectionFast n A α (Arena.entries N) r M p := by
  obtain ⟨he,hc⟩ := runInject_rank PrimeTable.framedTree A α o N hr hr' hn M u z w hm hu hz hw hp
  exact ⟨he,hc.trans (injectRankLimit_rows A α o N M hr' hp)⟩

theorem runCopies_fast (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (p : ℕ) (hp : 3 ≤ p) :
    let t := runCopies PrimeTable.framedTree A α o N p
    t.1 = (edgeSets (fun x => (N x).toFinset) p).card ∧ t.2.1 = 0 ∧
    t.2.2 ≤ injectionFast n A α (Arena.entries N) r 1 p + inputBits n p*(Nat.clog 2 (2*p.factorial)+1) := by
  obtain ⟨he,hz,hc⟩ := runCopies_rank PrimeTable.framedTree A α o N hr hr' hn hs p hp
  exact ⟨he,hz,hc.trans (Nat.add_le_add_right (injectRankLimit_rows A α o N 1 hr' hp) _)⟩

end DyadicRank.Cache.Slots.Deferred.Direct
