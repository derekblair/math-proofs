import MathProofs.DyadicRank.StoredHeadSpace

/-! Reopen just the candidate rows of the routed panel. The
addressed run agrees with the old transcript at every prime,
without needing to assume a sufficient arithmetic width. -/
noncomputable section
namespace DyadicRank.StoredHead
open Batch (bits lt_two_pow)
open Route (Input Panel panel row)
open StoredStream (clean sorted)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n q : ℕ} [Fact q.Prime] {N : Input n} {d : Bank}

def batch (A b q : ℕ) (d : Bank) (P : Panel n) {s : Finset (Fin n)} (u : Finset s) :=
  run A 0 b q d (fun i : u => (row P i.val.val).keys)

theorem batch_spec (hd : capacity N ≤ d.size) (b : ℕ) (xs ys : List (Fin n))
    (u : Finset xs.toFinset) :
    let P := (panel (clean N) xs ys).1
    let a := batch (bits (capacity N)) b q d P u
    a.1 = StoredStream.transcript b q P u ∧
      a.2.1.size = d.size ∧ a.2.2 ≤
        StoredPivot.batch (ZMod q) (Sparse.support N xs.toFinset ys.toFinset) u *
          rate (bits (capacity N)) n := by
  let R := fun i : u => Sparse.support N xs.toFinset ys.toFinset i.val
  have hl : (fun i : u => (row (panel (clean N) xs ys).1 i.val.val).keys) = sorted R := by
    funext i
    exact (StoredStream.panel_keys N xs ys i.val).trans
      (StoredStream.prepared N xs.toFinset ys.toFinset u i)
  have hi : Fintype.card u ≤ n := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ u).trans ((Fintype.card_coe xs.toFinset).le.trans
      ((Finset.card_le_univ xs.toFinset).trans (Fintype.card_fin n).le))
  have hc := pool_space N xs.toFinset ys.toFinset u
  obtain ⟨he,hw,ht⟩ := run_spec b q R hi (hc.trans hd) (hc.trans_lt (lt_two_pow _))
  dsimp only [batch]
  rw [hl,StoredStream.transcript_eq]
  exact ⟨he,hw.size,ht⟩

end DyadicRank.StoredHead
