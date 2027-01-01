import MathProofs.DyadicRank.StoredQuotBuckets

/-! A successful record increments the total payload by exactly
one. No scan of all possible target IDs is part of the algorithm. -/
namespace DyadicRank.StoredQuot
open Finset
open Sieve.Pinned.Discovery
variable {n : ℕ}

theorem record_mass (u : Buckets n) (a y : Fin n) :
    (∑ z, (images (record a y u) z).length) = (∑ z, (images u z).length)+1 := by
  have h (z : Fin n) : (images (record a y u) z).length =
      (images u z).length + if y = z then 1 else 0 := by
    by_cases e : z = y
    · subst z
      simp [read_record]
    · simp [read_record,e,Ne.symm e]
  simp_rw [h]
  rw [sum_add_distrib]
  simp

theorem group_mass (x : Fin n) (es : List (Key n)) :
    (∑ z, (images (group x es) z).length) ≤ es.length := by
  induction es with
  | nil => simp [group,images]
  | cons e es ih =>
    obtain ⟨a,y⟩ := e
    rw [group,List.length_cons]
    split
    · rw [record_mass]
      exact Nat.succ_le_succ ih
    · exact ih.trans (Nat.le_succ _)

theorem payload_mass (x : Fin n) (es : List (Key n)) :
    let u := group x es
    (∑ z ∈ u.touched.toFinset, ((images u z).length+1)) ≤ 2*es.length := by
  let u := group x es
  have hm : (∑ z ∈ u.touched.toFinset, (images u z).length) ≤ es.length :=
    (sum_le_sum_of_subset (subset_univ _)).trans (group_mass x es)
  have ht : u.touched.toFinset.card ≤ es.length :=
    u.touched.toFinset_card_le.trans (group_indexed x es).2
  dsimp only
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,two_mul]
  exact Nat.add_le_add hm ht

end DyadicRank.StoredQuot
