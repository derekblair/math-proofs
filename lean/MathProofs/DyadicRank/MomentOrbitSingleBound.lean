import MathProofs.DyadicRank.MomentOrbitSingle

/-! Dense output in the rank-dependent budget of a single key.
The promise replaces the degree survey and the permutation tests. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Cache.Slots.Deferred.Direct
open Cache (readInts)
open Route Sparse Sieve
open Sieve.Pinned (Rows Role)
open Batch (bits)
variable {n r p : ℕ}

theorem onePrice (n A α m r M p : ℕ) :
    pinsFast n A α m r M p 1 ≤ pinFixed n A α m r M p + pinMarginal n α r M p := by
  have h := pinsFast_affine n A α m r M p Nat.one_pos (le_refl 1)
  simp only [one_mul] at h
  exact h.trans (Nat.add_le_add (pinFixed_bound n A α m r M p) (pinMarginal_bound n α r M p))

set_option maxHeartbeats 1000000 in
theorem writeOne_bound (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (ht : EqualSites N w) (x : Fin n) (old : BankWord n M p) :
    let t := writeOne A α o N hr hr' M w x old
    readInts (Role p) (Fin n) t.1 = Matrix.of (Pinned.entry N w) ∧
      t.1.size = (2+p)*n ∧
      t.2 ≤ pinFixed n A α (Arena.entries N) r M p + pinMarginal n α r M p +
        dense n p (bits n) (bits M) := by
  obtain ⟨he,hs,hc⟩ := sendProfile_spec o N hn w hm hw (oneProfile A α o N hr hr' M w x old)
    0 _ (oneProfile_spec A α o N hr hr' hn M w hm hw hp ht x old)
  exact ⟨he,hs,hc.trans (Nat.add_le_add (onePrice n A α _ r M p) (dense_bound n M p))⟩

end DyadicRank.MomentWidth
