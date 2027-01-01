import MathProofs.Erdos151.RamseyTripleClasses
import MathProofs.Erdos151.RamseyFullLoad

/-! Charge the marks at the positive neighbors of x to the rows
outside its label. Include the private vertices in the same rows. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {U : Finset Point}

def privateSum (L : Point → Label) (K : Label) := ∑ a ∈ K, (group L a).card

theorem private_split (L : Point → Label) (K : Label) :
    privateSum L (other K) + privateSum L K = (once L).card :=
  (sum_sdiff (f := fun a => (group L a).card) (subset_univ K)).trans
    (Frozen.private_total L).symm

theorem private_bound (h : Rows A L) (K : Label) : privateSum L K ≤ K.card * 4 := by
  have bound := sum_le_sum (s := K) fun a _ => h.private_cap a
  rw [sum_const,smul_eq_mul] at bound
  exact bound

/-- Sum the restricted rows for any positive labels carried by K. -/
theorem inside_slots (h : Rows A L) {K : Label} {S : Finset Point}
    (inside : ∀ y ∈ S, L y ⊆ K) (two : ∀ y ∈ S, 2 ≤ (L y).card) :
    (∑ y ∈ S, (L y).card) + privateSum L K ≤ K.card * (3 + K.card) := by
  have used (y) (i : y ∈ S) :
      (∑ a ∈ K, if a ∈ L y then 1 else 0) = (L y).card := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (inside y i)]
  have bound := sum_le_sum (s := K) fun a i => mark_slots h inside two i
  rw [sum_add_distrib,sum_const,smul_eq_mul] at bound
  simp only [card_filter] at bound
  rw [sum_comm,sum_congr rfl used] at bound
  exact bound

theorem neighbor_slots (h : Rows A L) (x : Point) (many : ∀ y ∈ U, 2 ≤ (L y).card) :
    let K := other (L x)
    (neighborsIn A U x).card + Heavy.load A (fun y => extra (L y).card) U x +
      privateSum L K ≤ K.card * (3 + K.card) := by
  let S := neighborsIn A U x
  let K := other (L x)
  have inside (y) (i : y ∈ S) : L y ⊆ K := fun _ j =>
    mem_other.mpr fun k => disjoint_left.mp (h.apart _ _ (mem_neighbors.mp i).2) k j
  have two (y) (i : y ∈ S) := many y (mem_neighbors.mp i).1
  have used (y) (i : y ∈ S) : (L y).card = 1 + extra (L y).card := by
    have := two y i
    unfold extra
    omega
  have bound := inside_slots h inside two
  rw [sum_congr rfl used,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at bound
  exact bound

end Erdos151.MarkSums
