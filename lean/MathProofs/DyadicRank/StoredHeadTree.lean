import MathProofs.DyadicRank.StoredHeadBatch

/-! Apply the compact scan to singleton pools, merged pools
and finally to the retained rows for coefficient replay. -/
noncomputable section
namespace DyadicRank.StoredHead
open Batch (bits)
open Route (Input Panel panel)
open StoredStream (clean)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n q : ℕ} [Fact q.Prime] {N : Input n} {d : Bank}

def keep (A b q : ℕ) (d : Bank) (P : Panel n) {s : Finset (Fin n)} (u : Finset s) :=
  ((batch A b q d P u).1.1.map StoredPivot.Step.row).toFinset.image Subtype.val

def tree (A b q : ℕ) (d : Bank) (P : Panel n) (s : Finset (Fin n)) : ℕ → List s → Finset s
  | 0, vs => keep A b q d P vs.toFinset
  | h+1, vs =>
    let l := tree A b q d P s h (left vs)
    let r := tree A b q d P s h (right vs)
    keep A b q d P (l ∪ r)

theorem keep_eq (hd : capacity N ≤ d.size) (b : ℕ) (xs ys : List (Fin n))
    (u : Finset xs.toFinset) :
    let P := (panel (clean N) xs ys).1
    keep (bits (capacity N)) b q d P u = StoredStream.keep b q P u := by
  simp only [keep,(batch_spec (q := q) hd b xs ys u).1,StoredStream.keep]

theorem tree_eq (hd : capacity N ≤ d.size) (b : ℕ) (xs ys : List (Fin n))
    (h : ℕ) (vs : List xs.toFinset) :
    let P := (panel (clean N) xs ys).1
    tree (bits (capacity N)) b q d P xs.toFinset h vs =
      StoredStream.tree b q P xs.toFinset h vs := by
  induction h generalizing vs with
  | zero => exact keep_eq hd b xs ys _
  | succ h ih =>
    simp only [tree,ih,keep_eq (q := q) hd b xs ys,StoredStream.tree]

end DyadicRank.StoredHead
