import MathProofs.DyadicRank.MomentScaleBudget

/-! Rank dependence of the repeated part of the blocked signed solves.
The rank is a proof parameter, independent of the selected primes. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve
variable {n r p : ℕ}

theorem runPaths_rank (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Weight (Fin n))
    (hu : small M u) (hz : small M z) (hk : ∀ ws ∈ ks, ∀ f ∈ ws, small M f)
    (hp : 3 ≤ ks.length) :
    let m := internal ks
    let t := runPaths σ A α o N diag M ks u z
    t.1 = masked diag N ks u z ∧
    t.2 ≤ rankBudget σ A α o N r M m ks.length
      (MomentGrid.pathsBound n (depth o) (WordSieve.bits n M m) M α 1 m ks.length) := by
  obtain ⟨he,hc⟩ := runPaths_spec σ A α o N hr hr' diag M ks u z hu hz hk
  let m := internal ks
  have ht := MomentGrid.pathsBound_scale n (depth o) (WordSieve.bits n M m) M α m hr' hp
  exact ⟨he,hc.trans (budget_scale σ A α o N M m hr' hp ht)⟩

theorem runInject_rank (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n))
    (hm : 1 ≤ M) (hu : small M u) (hz : small M z) (hw : ∀ i, small M (w i)) (hp : 3 ≤ p) :
    let t := runInject σ A α o N M u z w
    t.1 = labeled o N 0 M u z w ∧ t.2 ≤ injectRankLimit σ A α o N r M p := by
  obtain ⟨he,hc⟩ := runInject_spec σ A α o N hr hr' hn M u z w hm hu hz hw
  exact ⟨he,hc.trans (injectLimit_scale σ A α o N M hr' hp)⟩

theorem runCopies_rank (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (p : ℕ) (hp : 3 ≤ p) :
    let t := runCopies σ A α o N p
    t.1 = (edgeSets (fun x => (N x).toFinset) p).card ∧ t.2.1 = 0 ∧
    t.2.2 ≤ injectRankLimit σ A α o N r 1 p + inputBits n p*(Nat.clog 2 (2*p.factorial)+1) := by
  obtain ⟨he,hz,hc⟩ := runCopies_spec σ A α o N hr hr' hn hs p hp
  exact ⟨he,hz,hc.trans (Nat.add_le_add_right (injectLimit_scale σ A α o N 1 hr' hp) _)⟩

end DyadicRank.Cache.Slots.Deferred.Direct
