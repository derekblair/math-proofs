import MathProofs.DyadicRank.StoredOrderLabels

/-! Use one vertex from each of three consecutive blocks.
All the strict arcs persist after adding the diagonal. -/
noncomputable section
namespace DyadicRank.StoredOrder
open Finset
open Route (Input)
open Sieve.Pinned (sources walks)
open StoredQuot (count labels)
open StoredCover (visits)
variable {m : ℕ} {D : Prop}

def shift (m j : ℕ) (hj : j ≤ 2*m) (i : Fin m) : Fin (3*m) :=
  ⟨j+i.val,by omega⟩

def slice (m j : ℕ) (hj : j ≤ 2*m) := univ.image (shift m j hj)

theorem slice_card (m j : ℕ) (hj : j ≤ 2*m) : (slice m j hj).card = m := by
  have hi : Function.Injective (shift m j hj) := by
    intro x y he
    exact Fin.ext (Nat.add_left_cancel (show j+x.val = j+y.val from congrArg Fin.val he))
  rw [slice,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem slice_range {j : ℕ} {hj : j ≤ 2*m} {x : Fin (3*m)} (hx : x ∈ slice m j hj) :
    j ≤ x.val ∧ x.val < j+m := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨Nat.le_add_right j i.val,Nat.add_lt_add_left i.isLt j⟩

theorem Rule.cubic {B : Input (3*m)} (h : Rule B D) :
    m^3 ≤ count B (labels B) := by
  let s := slice m m (by omega)
  have hs : s.card = m := slice_card m m (by omega)
  have hb (a : Fin (3*m)) (ha : a ∈ s) :
      m*m ≤ (sources B a).card * (B a).toFinset.card := by
    obtain ⟨hl,hr⟩ := slice_range ha
    refine Nat.mul_le_mul ?_ ?_
    · refine (slice_card m 0 (Nat.zero_le _)).symm.trans_le (card_le_card ?_)
      intro x hx
      have ht := (slice_range hx).2
      exact mem_filter.mpr ⟨mem_univ _,(h x a).mpr (Or.inl (by omega))⟩
    · refine (slice_card m (2*m) le_rfl).symm.trans_le (card_le_card ?_)
      intro y hy
      have ht := (slice_range hy).1
      exact List.mem_toFinset.mpr ((h a y).mpr (Or.inl (by omega)))
  rw [h.total,walks]
  calc
    _ = ∑ _a ∈ s, m*m := by rw [sum_const,Nat.nsmul_eq_mul,hs]; ring
    _ ≤ ∑ a ∈ s, (sources B a).card * (B a).toFinset.card := sum_le_sum hb
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem both_counts (m : ℕ) :
    let N := tournament (3*m)
    m^3 ≤ count N (labels N) ∧ m^3 ≤ visits N :=
  ⟨(strict_rule (3*m)).cubic,(closed_rule (3*m)).cubic⟩

end DyadicRank.StoredOrder
