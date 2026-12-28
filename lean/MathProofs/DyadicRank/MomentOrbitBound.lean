import MathProofs.DyadicRank.MomentOrbitOutput

/-! The same affine width estimate now uses the smaller cap. The
added term covers the permutation tests, doubling and key lookups. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Cache.Slots.Deferred.Direct
open Cache (readInts)
open Route Sparse Sieve
open Sieve.Pinned (Rows Role)
variable {n r p z : ℕ}

def orbitEstimate (n A α m r M p z : ℕ) :=
  pinEstimate n A α m r M p z + orbitExtra n m p α M

set_option maxHeartbeats 1000000 in
theorem writeOrbit_bound (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (e : Equiv.Perm (Fin n)) (old : BankWord n M p) (hz : orbitSize N M w e ≤ z) :
    let t := writeOrbit A α o N hr hr' M w e old
    readInts (Role p) (Fin n) t.1 = Matrix.of (Pinned.entry N w) ∧
      t.1.size = (2+p)*n ∧ t.2 ≤ orbitEstimate n A α (Arena.entries N) r M p z := by
  obtain ⟨he,hs,hc⟩ := sendProfile_spec o N hn w hm hw (orbitProfile A α o N hr hr' M w e old)
    0 _ (orbitProfile_spec A α o N hr hr' hn M w hm hw hp e old hz)
  rw [Nat.add_zero,Nat.add_right_comm (pinBudget n A α _ r M p z)] at hc
  exact ⟨he,hs,hc.trans (Nat.add_le_add_right (pinEstimate_bound n A α _ r M p z) _)⟩

end DyadicRank.MomentWidth
