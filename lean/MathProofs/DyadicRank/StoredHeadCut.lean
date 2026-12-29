import MathProofs.DyadicRank.StoredHeadSeries
import MathProofs.DyadicRank.StoredWordNodes

/-! Each directed cut pays for every candidate scan and the last
basis scan. Retain the directory openings and all binary probes. -/
noncomputable section
namespace DyadicRank.StoredHead
open Batch (bits)
open Route (Input panel)
open StoredStream (clean readRate visits visits_le)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n q : ℕ} [Fact q.Prime] {N : Input n} {d : Bank}

def cut (b q : ℕ) [Fact q.Prime] (d : Bank) (N : Input n) (xs ys : List (Fin n)) :=
  let P := (panel (clean N) xs ys).1
  let a := StoredPivot.plan (ZMod q) (Sparse.support N xs.toFinset ys.toFinset)
  let z := series (bits (capacity N)) b q P a.batches d
  let v := batch (bits (capacity N)) b q z.2.1 P a.ids
  visits q N xs.toFinset ys.toFinset + (z.2.2 + v.2.2)

def access (N : Input n) := readRate n + rate (bits (capacity N)) n

theorem cut_le (hd : capacity N ≤ d.size) (b : ℕ) (xs ys : List (Fin n)) :
    cut b q d N xs ys ≤ StoredPivot.cutFee q N xs.toFinset ys.toFinset * access N := by
  let R := Sparse.support N xs.toFinset ys.toFinset
  let a := StoredPivot.plan (ZMod q) R
  obtain ⟨_,hs,hc⟩ := series_spec (q := q) hd b xs ys a.batches
  have ht := (batch_spec (q := q) (hd.trans_eq hs.symm) b xs ys a.ids).2.2
  rw [access,Nat.mul_add]
  refine Nat.add_le_add (visits_le N _ _) ((Nat.add_le_add hc ht).trans ?_)
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ (StoredPivot.replayFee (ZMod q) R a.ids)).trans
    (Nat.le_add_right _ _))

end DyadicRank.StoredHead
