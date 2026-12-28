import MathProofs.DyadicRank.MomentPinOutput

/-! Remove both the selected set and the prime list from the
upper bound. The guarded estimate can also use a tighter support cap. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Sieve
open Sieve.Pinned (Rows Role)
variable {n r p M z : ℕ}

def pinBudget (n A α e r M p z : ℕ) :=
  let t := WordSieve.rounds n M p
  sparseFront n e α M p + testLimit n p M + keyFee n p +
    (pinSetup n A α e r M p t + z*pinPrice n α r M p t)

theorem sparseBudget_le (A α r : ℕ) (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j))
    (hz : (sparsePins (pinDegrees N) M w).card ≤ z) :
    sparseBudget A α r M N w ≤ pinBudget n A α (Arena.entries N) r M p z := by
  dsimp only [sparseBudget,pinBudget]
  split
  · rename_i hg
    exact Nat.add_le_add_left (pinsFast_affine n A α _ r M p (sparsePins_pos hw hg) hz) _
  · exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

set_option maxHeartbeats 1000000 in
theorem writeSparse_fast (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (old : BankWord n M p) :
    let t := writeSparse A α o N hr hr' M w old
    let e := Arena.entries N
    let L := fun z => pinBudget n A α e r M p z + sendFee (outputBits n M p+1) ((2+p)*n)
    readInts (Role p) (Fin n) t.1 = Matrix.of (Pinned.entry N w) ∧
      t.1.size = (2+p)*n ∧ t.2 ≤ L (pinSupport N M w) ∧ t.2 ≤ L (pinCap n e p p) := by
  obtain ⟨he,hs,hc⟩ := writeSparse_spec A α o N hr hr' hn M w hm hw hp old
  have hp' : 0 < p := by omega
  have aux (j : ℕ) (h : (sparsePins (pinDegrees N) M w).card ≤ j) :=
    hc.trans (Nat.add_le_add_right (sparseBudget_le A α r N hw h) _)
  exact ⟨he,hs,aux _ (sparsePins_support N hw hp'),aux _ (sparsePins_raw N hw hp')⟩

end DyadicRank.Cache.Slots.Deferred.Direct
