import MathProofs.Erdos151.RamseyLeafOverlap

/-! Three independent sixes see at least fifteen distinct vertices.
If no pair shares two neighbors, inclusion-exclusion suffices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {x y z : Point}

theorem adjacent_free_symm (i : y ∈ dual A univ x) : x ∈ dual A univ y :=
  mem_dual.mpr ⟨mem_univ _,(mem_dual.mp i).2.1.symm,fun e => (mem_dual.mp i).2.2 e.symm⟩

theorem common_eq_inter (A : SimpleGraph Point) (x y : Point) :
    label A univ x y = neighborsIn A univ x ∩ neighborsIn A univ y := by
  ext
  simp only [mem_label,mem_inter,mem_neighbors,mem_univ,true_and]

theorem union_count (A : SimpleGraph Point) (x y z : Point) :
    (neighborsIn A univ x ∪ neighborsIn A univ y ∪ neighborsIn A univ z).card +
      (label A univ x y).card + (label A univ x z ∪ label A univ y z).card =
      (neighborsIn A univ x).card + (neighborsIn A univ y).card +
        (neighborsIn A univ z).card := by
  simp only [common_eq_inter,← union_inter_distrib_right]
  have := card_union_add_card_inter (neighborsIn A univ x) (neighborsIn A univ y)
  have := card_union_add_card_inter (neighborsIn A univ x ∪ neighborsIn A univ y)
    (neighborsIn A univ z)
  omega

theorem fifteen (h : Thin A univ 8)
    (a : x ∈ sixes A) (b : y ∈ sixes A) (c : z ∈ sixes A)
    (i : y ∈ dual A univ x) (j : z ∈ dual A univ x) (k : z ∈ dual A univ y) :
    15 ≤ (neighborsIn A univ x ∪ neighborsIn A univ y ∪ neighborsIn A univ z).card := by
  have big {u v w} (d : u ∈ sixes A) (e : v ∈ sixes A) (f : w ∈ sixes A)
      (p : v ∈ dual A univ u) (q : w ∈ dual A univ u) (r : w ∈ dual A univ v)
      (two : 2 ≤ (label A univ u v).card) :
      15 ≤ (neighborsIn A univ u ∪ neighborsIn A univ v ∪ neighborsIn A univ w).card := by
    have := LowPairs.common h (mem_dual.mp p).2.1.symm
      (mem_sixes.mp d).le (mem_sixes.mp e).le (by decide)
    have := third_six h d e f p q r (by omega)
    have t := union_count A u v w
    rw [mem_sixes.mp d,mem_sixes.mp e,mem_sixes.mp f] at t
    omega
  by_cases xy : 2 ≤ (label A univ x y).card
  · exact big a b c i j k xy
  by_cases xz : 2 ≤ (label A univ x z).card
  · rw [union_assoc,union_comm (neighborsIn A univ y),← union_assoc]
    exact big a c b j i (adjacent_free_symm k) xz
  by_cases yz : 2 ≤ (label A univ y z).card
  · rw [union_assoc,union_comm]
    exact big b c a k (adjacent_free_symm i) (adjacent_free_symm j) yz
  have := card_union_le (label A univ x z) (label A univ y z)
  have t := union_count A x y z
  rw [mem_sixes.mp a,mem_sixes.mp b,mem_sixes.mp c] at t
  omega

end Erdos151.MarkSums.WalkDeficit
