import MathProofs.DyadicRank.MomentWidthBudget

/-! Signed totals with polynomial row allowances for fixed patterns.
These statements bound the returned charges, including the framed screen. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Cache.Slots.Deferred.Direct
open Route Sparse Hier Sieve
variable {n r p : ℕ}

def pathsEstimate (n A α e r M m p : ℕ) :=
  let b := residue (bits n) (bits M) (bits m)
  estimate n A α e r M m p (pathsPrice (bits n) b (bits M) α m p)

theorem runPaths_bound (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (diag : Bool) (M : ℕ) (ks : List (Weights (Fin n))) (u z : Weight (Fin n))
    (hu : small M u) (hz : small M z) (hk : ∀ ws ∈ ks, ∀ f ∈ ws, small M f)
    (hp : 3 ≤ ks.length) :
    let t := runPaths PrimeTable.framedTree A α o N diag M ks u z
    t.1 = masked diag N ks u z ∧
    t.2 ≤ pathsEstimate n A α (Arena.entries N) r M (internal ks) ks.length := by
  obtain ⟨he,hc⟩ := runPaths_fast A α o N hr hr' diag M ks u z hu hz hk hp
  exact ⟨he,hc.trans (estimate_bound n A α _ r M _ ks.length
    (paths_bound n M α (internal ks) ks.length (residue_digits n M (internal ks))))⟩

theorem runInject_bound (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n))
    (hm : 1 ≤ M) (hu : small M u) (hz : small M z) (hw : ∀ i, small M (w i)) (hp : 3 ≤ p) :
    let t := runInject PrimeTable.framedTree A α o N M u z w
    t.1 = labeled o N 0 M u z w ∧ t.2 ≤ injectEstimate n A α (Arena.entries N) r M p := by
  obtain ⟨he,hc⟩ := runInject_fast A α o N hr hr' hn M u z w hm hu hz hw hp
  exact ⟨he,hc.trans (injection_bound n A α _ r M p)⟩

theorem runCopies_bound (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (p : ℕ) (hp : 3 ≤ p) :
    let t := runCopies PrimeTable.framedTree A α o N p
    t.1 = (edgeSets (fun x => (N x).toFinset) p).card ∧ t.2.1 = 0 ∧
    t.2.2 ≤ injectEstimate n A α (Arena.entries N) r 1 p +
      (1+bits n*(2+p))*(Batch.bits (2*p.factorial)+1) := by
  obtain ⟨he,hz,hc⟩ := runCopies_fast A α o N hr hr' hn hs p hp
  have hw := Nat.add_le_add_left (Nat.mul_le_mul_right (2+p) (clog_digits n)) 1
  exact ⟨he,hz,hc.trans (Nat.add_le_add (injection_bound n A α _ r 1 p)
    (Nat.mul_le_mul hw (Nat.succ_le_succ (clog_digits _))))⟩

end DyadicRank.MomentWidth
