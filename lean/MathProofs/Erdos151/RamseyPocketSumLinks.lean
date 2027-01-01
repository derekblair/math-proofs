import MathProofs.Erdos151.RamseyPocketSumSets
import MathProofs.Erdos151.RamseyTripleWalks

/-! Count the copies of an oriented edge when one center is omitted.
The endpoints cannot both be lost at the same center. The identity
also applies to links from a set to itself. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen.PocketSum

variable {A : SimpleGraph (Fin 34)} {X Y C : Finset (Fin 34)} {d e : ℕ}

theorem erase_links (h : Thin A univ 8) (X Y : Finset (Fin 34)) (a : Fin 34) :
    links A (keep A X a) (keep A Y a) + links A (neighborsIn A X a) Y +
      links A (neighborsIn A Y a) X = links A X Y := by
  let R := neighborsIn A X a
  let T := neighborsIn A Y a
  have free : links A T R = 0 := by
    apply sum_eq_zero
    intro x i
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y j
    obtain ⟨m,f⟩ := mem_neighbors.mp j
    exact h.tf (mem_univ a) (mem_univ x) (mem_univ y)
      (mem_neighbors.mp i).2 (mem_neighbors.mp m).2 f
  have sx : Disjoint (keep A X a) R := sdiff_disjoint
  have sy : Disjoint (keep A Y a) T := sdiff_disjoint
  have ex : keep A X a ∪ R = X := sdiff_union_of_subset (filter_subset _ _)
  have ey : keep A Y a ∪ T = Y := sdiff_union_of_subset (filter_subset _ _)
  have left := links_add (G := A) (U := Y) sx
  have right := links_split (G := A) (U := keep A X a) sy
  have swap := links_split (G := A) (U := T) sx
  rw [ex] at left
  rw [ey,links_flip A (keep A X a) T] at right
  rw [ex,free] at swap
  change links A (keep A X a) (keep A Y a) + links A R Y + links A T X = _
  omega

theorem lost_links (Y : Finset (Fin 34)) (deg : ∀ x ∈ X, (neighborsIn A C x).card = d) :
    (∑ a ∈ C, links A (neighborsIn A X a) Y) = d * links A X Y := by
  unfold links
  rw [MarkSums.TripleWalks.by_middle,mul_sum]
  apply sum_congr rfl
  intro x i
  rw [deg x i]

theorem sum_links (h : Thin A univ 8) (n : C.card = 4)
    (left : ∀ x ∈ X, (neighborsIn A C x).card = d)
    (right : ∀ y ∈ Y, (neighborsIn A C y).card = e) :
    (∑ a ∈ C, links A (keep A X a) (keep A Y a)) + d * links A X Y + e * links A X Y =
      4 * links A X Y := by
  have total := sum_congr (s₁ := C) rfl fun a _ => erase_links h X Y a
  rw [sum_add_distrib,sum_add_distrib,lost_links Y left,lost_links X right,
    links_flip A Y X,sum_const,smul_eq_mul,n] at total
  exact total

end Erdos151.Frozen.PocketSum
