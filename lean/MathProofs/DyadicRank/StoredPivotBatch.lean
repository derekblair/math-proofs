import MathProofs.DyadicRank.StoredPivotCharge

/-! A candidate batch of size k ≤ 2r pays O(k r²) for its
transform and updates. Charge its active columns by their support
mass in the parent, including empty and deficient batches. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Finset
open Sparse (mass Plan)
variable {I J : Type} [LinearOrder I] [LinearOrder J] [Fintype J]

def batch (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) (t : Finset I) :=
  scanFee K (fun i : t => R i.val)

def bill (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) (a : Plan I) :=
  (a.batches.map (batch K R)).sum

def room (R : I → Finset J) (r : ℕ) (s : Finset I) := 6*r*mass R s + 16*r^2*s.card

theorem batch_bound (K : Type) [Field K] [DecidableEq K] (R : I → Finset J)
    {r : ℕ} {s t : Finset I} (hs : t ⊆ s) (ht : t.card ≤ 2*r) :
    batch K R t ≤ room R r s := by
  have hm : mass (fun i : t => R i.val) univ = mass R t :=
    sum_attach t (fun i => (R i).card)
  have h := scan_bound K (fun i : t => R i.val)
  dsimp only at h
  rw [Fintype.card_coe,hm] at h
  have hx : mass R t ≤ mass R s := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  have hy : t.card^3 ≤ (2*r)^2*s.card := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ht 2) (card_le_card hs)
  exact h.trans ((Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hx)
    (Nat.mul_le_mul_left _ hy)).trans_eq (by unfold room; ring))

omit [Fintype J] [LinearOrder J] in
theorem room_split (R : I → Finset J) (r : ℕ) {vs : List I} (hn : vs.Nodup) :
    room R r (left vs).toFinset + room R r (right vs).toFinset = room R r vs.toFinset := by
  have h := (shores hn).2.2
  unfold room mass
  rw [← Sparse.partition vs,sum_union h,card_union_of_disjoint h]
  ring

end DyadicRank.StoredPivot
