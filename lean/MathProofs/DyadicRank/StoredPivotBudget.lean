import MathProofs.DyadicRank.StoredPivotBatch

/-! Charge one batch per node, one further scan at the root and
one replay per target. Repeated support probes in the replay are
included even for constant or identically zero rows. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Finset
open Sparse (mass)
variable {I J : Type} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

omit [Fintype I] in
theorem tree_bound (K : Type) [Field K] [DecidableEq K] (R : I → Finset J)
    {r : ℕ} (hr : 1 ≤ r) (hk : (mat K R).rank ≤ r) (d : ℕ) (vs : List I)
    (hn : vs.Nodup) (hd : vs.length ≤ 2^d) :
    bill K R (tree K R d vs) ≤ (d+1)*room R r vs.toFinset := by
  induction d generalizing vs with
  | zero =>
    have ht : vs.toFinset.card ≤ 2*r := vs.toFinset_card_le.trans (by rw [pow_zero] at hd; omega)
    simpa [bill,tree] using batch_bound K R (s := vs.toFinset) Subset.rfl ht
  | succ d ih =>
    obtain ⟨hl,hu,_⟩ := shores hn
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have h₂ : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    let a := tree K R d (left vs)
    let b := tree K R d (right vs)
    obtain ⟨ha,ca,_⟩ := tree_spec K R d (left vs)
    obtain ⟨hb,cb,_⟩ := tree_spec K R d (right vs)
    have hs : a.ids ∪ b.ids ⊆ vs.toFinset :=
      (union_subset_union ha hb).trans (Sparse.partition vs).subset
    have ht : (a.ids ∪ b.ids).card ≤ 2*r := by
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add (ca.trans hk) (cb.trans hk))
    have h := Nat.add_le_add (batch_bound K R hs ht)
      (Nat.add_le_add (ih _ hl h₁) (ih _ hu h₂))
    rw [← Nat.mul_add,room_split R r hn] at h
    simp only [bill,tree,List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    exact h.trans_eq (by ring)

/-- Initialize k entries, then pay k+1 support probes, 2k operations
for a dot product, a subtraction and 2k operations for the update. -/
def replayFee (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) (s : Finset I) :=
  Fintype.card I * (s.card + (run K (fun i : s => R i.val)).length*(5*s.card+2))

def total (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) :=
  let a := plan K R
  bill K R a + batch K R a.ids + replayFee K R a.ids

theorem total_bound (K : Type) [Field K] [DecidableEq K] (R : I → Finset J)
    {r : ℕ} (hr : 1 ≤ r) (hk : (mat K R).rank ≤ r) :
    total K R ≤ (Nat.clog 2 (Fintype.card I)+2)*room R r univ + Fintype.card I*(8*r^2) := by
  let d := Nat.clog 2 (Fintype.card I)
  let s := (plan K R).ids
  have h := tree_bound K R hr hk d (order I) (sort_nodup _ _)
    (by rw [order_length]; exact Nat.le_pow_clog (by decide) _)
  rw [ordered] at h
  have hs : s.card ≤ r := (factor K R).1.trans hk
  have ht := batch_bound K R (s := univ) (t := s) (subset_univ _) (by omega : s.card ≤ 2*r)
  have hl := (run_spec K (fun i : s => R i.val)).1.trans (Matrix.rank_le_card_height _)
  rw [Fintype.card_coe] at hl
  refine Nat.add_le_add ((Nat.add_le_add h ht).trans_eq ?_) (Nat.mul_le_mul_left _ ?_)
  · change (d+1)*room R r univ + room R r univ = (d+2)*room R r univ
    ring
  · exact (Nat.add_le_add hs (Nat.mul_le_mul (hl.trans hs)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hs) 2))).trans (by nlinarith)

end DyadicRank.StoredPivot
