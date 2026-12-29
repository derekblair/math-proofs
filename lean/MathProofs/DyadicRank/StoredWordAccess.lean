import MathProofs.DyadicRank.StoredWordReads

/-! Count the actual pool sizes, one final opening, the target
and basis probes in replay, and the right bank on its own shore.
No reads are needed to set the known exterior zeros. -/
noncomputable section
namespace DyadicRank.StoredStream
open Sparse (support)
open Route (Input)
variable {n q : ℕ} [Fact q.Prime]

def requestsAt (q : ℕ) [Fact q.Prime] (N : Input n) (s t : Finset (Fin n)) :=
  let R := support N s t
  let a := StoredPivot.plan (ZMod q) R
  (a.batches.map Finset.card).sum + a.ids.card + probes q R a.ids + t.card*a.ids.card

theorem requests_le (N : Input n) (s t : Finset (Fin n)) :
    requestsAt q N s t ≤ StoredPivot.cutFee q N s t := by
  let R := support N s t
  let a := StoredPivot.plan (ZMod q) R
  have hc : (a.batches.map Finset.card).sum ≤ StoredPivot.bill (ZMod q) R a :=
    List.sum_le_sum fun u _ => opens_le (q := q) R u
  have he : (StoredPivot.strip (ZMod q) N s t).length = a.ids.card := by
    rw [StoredPivot.strip,List.length_map,StoredPivot.order_length,Fintype.card_coe]
  unfold StoredPivot.cutFee
  rw [he]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc (opens_le (q := q) R a.ids))
    (probes_le (q := q) R a.ids)) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

theorem nodes_le (N : Input n) (s t : Finset (Fin n)) :
    requestsAt q N s t * readRate n ≤ StoredPivot.cutFee q N s t * readRate n :=
  Nat.mul_le_mul_right _ (requests_le N s t)

end DyadicRank.StoredStream
