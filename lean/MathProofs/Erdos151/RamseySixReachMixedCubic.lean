import MathProofs.Erdos151.RamseySixReachCount

/-! At nine edges on the doubles, the three neighbors of the
degree-six triple see all three other doubles. The two doubles
at the degree-five triple would then both have degree seven. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y v : Point}

theorem Data.mixed_cubic (p : Data A L D) (b : (L y).card = 3) (no : ¬ A.Adj x y)
    (dx : (neighborsIn A univ x).card = 5) (dy : (neighborsIn A univ y).card = 6)
    (hi : mass A univ ≤ 260) (out : Outside A D x y)
    (left : (neighborsIn A D x).card = 2) (right : (neighborsIn A D y).card = 3)
    (i : v ∈ neighborsIn A D x) (j : v ∉ neighborsIn A D y) (m : mass A D = 18) :
    False := by
  let C := neighborsIn A D y
  change C.card = 3 at right
  have sub : C ⊆ D := filter_subset _ _
  have zero : mass A C = 0 := links_independent (side_ind p.rows.thin.tf D y)
  have cross := cubic_full p.rows.thin.tf sub right p.size m (by omega)
  have high (u) (k : u ∈ neighborsIn A D x) : 7 ≤ (neighborsIn A univ u).card := by
    have d := (mem_neighbors.mp k).1
    have miss : u ∉ C := by
      intro c
      have hit := cross u c v (mem_sdiff.mpr ⟨(mem_neighbors.mp i).1,j⟩)
      exact side_ind p.rows.thin.tf D x k i hit
    have inc : C ⊆ label A univ y u := by
      intro z l
      exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp l).2,
        (cross z l u (mem_sdiff.mpr ⟨d,miss⟩)).symm⟩
    have ne : y ≠ u := fun eq => p.out b (eq.symm ▸ d)
    by_contra! small
    have := LowPairs.common p.rows.thin ne dy.le
      (show (neighborsIn A univ u).card ≤ 6 by omega) (by omega)
    have := card_le_card inc
    omega
  have each (u) (k : u ∈ neighborsIn A univ x) :
      8 ≤ (neighborsIn A univ u).card + (if u ∈ D then 1 else 0) := by
    have e := (mem_neighbors.mp k).2
    split
    · exact Nat.succ_le_succ (high u (mem_neighbors.mpr ⟨‹u ∈ D›,e⟩))
    simpa only [add_zero] using (out u ‹u ∉ D› e.ne.symm (fun eq => no (eq ▸ e))).ge
  have eq : (neighborsIn A univ x).filter (· ∈ D) = neighborsIn A D x := by
    ext u
    simp only [mem_filter,mem_neighbors,mem_univ,true_and,and_comm]
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,dx,sum_add_distrib,← card_filter,eq,left] at total
  have bound := (distant_five p.rows.thin dx).2
  unfold rowsum at bound
  omega

end Erdos151.MarkSums.SixPairs
