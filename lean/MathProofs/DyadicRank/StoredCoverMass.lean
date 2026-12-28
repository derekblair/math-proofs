import MathProofs.DyadicRank.StoredCoverBuckets

/-! The payload contains one record per walk. A touched bucket
can charge its single header to at least one such record. -/
namespace DyadicRank.StoredCover
open Finset
open Sieve.Pinned.Discovery (Key images)
variable {n : ℕ}

theorem group_mass (es : List (Key n)) :
    (∑ z, (images (group es) z).length) = es.length := by
  induction es with
  | nil => simp [group,images]
  | cons t es ih =>
    obtain ⟨a,y⟩ := t
    rw [group,List.length_cons,StoredQuot.record_mass,ih]

theorem payload_mass (es : List (Key n)) :
    let u := group es
    (∑ z ∈ u.touched.toFinset, ((images u z).length+1)) ≤ 2*es.length := by
  let u := group es
  have hm : (∑ z ∈ u.touched.toFinset, (images u z).length) ≤ es.length :=
    (sum_le_sum_of_subset (subset_univ _)).trans_eq (group_mass es)
  have ht : u.touched.toFinset.card ≤ es.length :=
    u.touched.toFinset_card_le.trans (group_indexed es).2
  dsimp only
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,two_mul]
  exact Nat.add_le_add hm ht

end DyadicRank.StoredCover
