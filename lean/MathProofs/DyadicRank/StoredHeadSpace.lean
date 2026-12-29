import MathProofs.DyadicRank.StoredHeadRun
import MathProofs.DyadicRank.StoredWordPanelFeed

/-! One slice suffices for every candidate pool on either shore.
The maximum uses only the raw length and the order, even for
repeated input entries or a rank drop in the evaluation field. -/
noncomputable section
namespace DyadicRank.StoredHead
open Finset
open Batch (bits)
open Route (Input)
open Sparse (mass support)
open StoredStream (sorted)
variable {n : ℕ}

def space (n e : ℕ) := (e+n)*bits n

def capacity (N : Input n) := space n (Arena.entries N)

theorem pool_space (N : Input n) (s t : Finset (Fin n)) (u : Finset s) :
    0+cells (sorted (fun i : u => support N s t i.val)) (StoredPivot.order u)*bits n ≤
      capacity N := by
  let R := support N s t
  have he : mass (fun i : u => R i.val) univ = mass R u :=
    sum_attach u (fun i => (R i).card)
  have hs : mass R u ≤ mass R univ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have ht : mass R univ = Sparse.arcs N s t :=
    sum_attach s (fun x => ((N x).toFinset ∩ t).card)
  have ha : Sparse.arcs N s t ≤ ∑ x ∈ s, (N x).length :=
    sum_le_sum fun x _ => (card_le_card inter_subset_left).trans (N x).toFinset_card_le
  have hb : (∑ x ∈ s, (N x).length) ≤ Arena.entries N :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hu : Fintype.card u ≤ n := by
    rw [Fintype.card_coe]
    exact (card_le_univ u).trans ((Fintype.card_coe s).le.trans
      ((card_le_univ s).trans (Fintype.card_fin n).le))
  rw [Nat.zero_add,cells_eq]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add
    (he.trans_le (hs.trans (ht.trans_le (ha.trans hb)))) hu)

end DyadicRank.StoredHead
