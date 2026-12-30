import MathProofs.DyadicRank.MomentTwinMinimum
import MathProofs.DyadicRank.MomentTwinRank

/-! The caller chooses only a diagonal. The host supplies the two
partitions, and no trial of a candidate grouping is required. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache (readInts)
open MomentPrune (prune selected)
open MomentTail (window walkPrice)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r : ℕ}

def autoWrite (N : Input n) (D : Fin n → Bool) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let t := discover (augment N D)
  let y := t.1.writer N D M w old
  (y.1,t.2+y.2)

def autoPrice (n e h u r p : ℕ) := findPrice n (e+n) h + price n e h u r p

def units (N : Input n) (D : Fin n → Bool) (M : ℕ) (w : Rows n p) :=
  min (canonical (augment N D)).volume (walks (prune (selected N M w) N))

set_option maxHeartbeats 1200000 in
theorem auto_tail (N : Input n) (D : Fin n → Bool)
    (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (r : ℕ)
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := autoWrite N D M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧ y.1.size = (2+p)*n ∧
      y.2 ≤ autoPrice n (Arena.entries N) (bits n) (bits M) r p +
        (units N D M w - window n (Arena.entries N) r p)*
          (walkPrice (bits n) (bits M) p + rate (bits n) (bits M) p) := by
  let B := augment N D
  have hf := (discover_spec B (augmented_length N D)).2
  obtain ⟨he,hs,hc⟩ := (canonical B).writer_tail N D o hn w hm hw hp r old
  have hv : (canonical B).costUnits N D M w = units N D M w :=
    (canonical B).score_eq (prune (selected N M w) N) (canonical_valid B)
  rw [hv] at hc
  rw [autoPrice,Nat.add_assoc (findPrice _ _ _)]
  exact ⟨he,hs,Nat.add_le_add hf hc⟩

set_option maxHeartbeats 800000 in
theorem auto_rank (N : Input n) (D : Fin n → Bool)
    (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (old : InitialBank (WordSieve.bound n M p))
    (h : units N D M w ≤ window n (Arena.entries N) r p) :
    let y := autoWrite N D M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ autoPrice n (Arena.entries N) (bits n) (bits M) r p := by
  obtain ⟨he,hs,hc⟩ := auto_tail N D o hn w hm hw hp r old
  rw [Nat.sub_eq_zero_of_le h,Nat.zero_mul,Nat.add_zero (autoPrice n (Arena.entries N) (bits n) (bits M) r p)] at hc
  exact ⟨he,hs,hc⟩

theorem units_le (N : Input n) (D : Fin n → Bool) (M : ℕ) (w : Rows n p)
    {C : Maps n} (h : C.Valid (augment N D)) :
    units N D M w ≤ min C.volume (walks N) :=
  min_le_min (canonical_min h) (MomentPrune.walks_le _ N)

end DyadicRank.MomentTwin
