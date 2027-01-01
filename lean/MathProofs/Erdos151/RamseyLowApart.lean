import MathProofs.Erdos151.RamseyLowNeighbors

/-! Two nonadjacent fives use the entire deficit on their disjoint
closed neighborhoods. At least three vertices in either open
neighborhood have degree seven. Hence all twelve vertices are low. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Low127
open SixPairs

variable {A : SimpleGraph Point} {x y : Point}

private theorem outside (no : ¬ A.Adj x y) :
    Disjoint (side A x ∪ side A y) ({x,y} : Finset Point) := by
  refine disjoint_left.mpr fun v i j => ?_
  rw [mem_insert,mem_singleton] at j
  rcases j with rfl|rfl <;> rcases mem_union.mp i with k|k
  · exact (mem_neighbors.mp k).2.ne rfl
  · exact no (mem_neighbors.mp k).2.symm
  · exact no (mem_neighbors.mp k).2
  exact (mem_neighbors.mp k).2.ne rfl

private theorem cover (h : Thin A univ 8) (m : mass A univ = 254) (ne : x ≠ y)
    (no : ¬ A.Adj x y) (dx : (neighborsIn A univ x).card = 5)
    (dy : (neighborsIn A univ y).card = 5) :
    low A ⊆ (side A x ∪ side A y) ∪ {x,y} := by
  let S := (side A x ∪ side A y) ∪ {x,y}
  intro v i
  by_contra miss
  have total := balance h univ
  rw [card_univ,Fintype.card_fin] at total
  unfold mass at m
  have cap := sum_le_sum_of_subset (f := debt A) (subset_univ (insert v S))
  unfold S at cap
  rw [sum_insert miss,sum_union (outside no),sum_union (separate h ne dx dy),sum_pair ne,
    show debt A x = 3 by rw [debt,dx],show debt A y = 3 by rw [debt,dy]] at cap
  have pos : 0 < debt A v := Nat.sub_pos_of_lt (mem_filter.mp i).2
  have := (five_needs h (show mass A univ = 254 from m) dx).1
  have := (five_needs h (show mass A univ = 254 from m) dy).1
  omega

private theorem full_side (h : Thin A univ 8) (m : mass A univ = 254) (ne : x ≠ y)
    (no : ¬ A.Adj x y) (dx : (neighborsIn A univ x).card = 5)
    (dy : (neighborsIn A univ y).card = 5) : 5 ≤ (side A x).card := by
  let F := (distant A univ y).erase x
  have many : 3 ≤ F.card := by
    have := (five_needs h m dy).2
    unfold F
    by_cases i : x ∈ distant A univ y
    · rw [card_erase_of_mem i]; omega
    rw [erase_eq_of_notMem i]; omega
  have all := cover h m ne no dx dy
  have sub : F ⊆ side A x := by
    intro v i
    obtain ⟨vx,j⟩ := mem_erase.mp i
    obtain ⟨_,vy,miss⟩ := mem_dual.mp (mem_filter.mp j).1
    have k : v ∈ low A := mem_filter.mpr ⟨mem_univ _,by have := distant_degree h j; omega⟩
    rcases mem_union.mp (all k) with a|a
    · exact (mem_union.mp a).resolve_right fun b => miss (mem_neighbors.mp b).2
    simp [vx,vy] at a
  have each (v) (i : v ∈ side A x) : debt A v + (if v ∈ F then 1 else 0) ≤ 2 := by
    have e := (mem_neighbors.mp i).2
    unfold debt
    split
    next j =>
      have far := (mem_erase.mp j).2
      suffices 7 ≤ (neighborsIn A univ v).card by omega
      by_contra! small
      obtain ⟨u,k,ux,g⟩ := other_low h m e (by omega)
      rcases mem_union.mp (all k) with a|a
      · rcases mem_union.mp a with b|b
        · exact h.tf (mem_univ _) (mem_univ _) (mem_univ _) e (mem_neighbors.mp b).2 g
        exact distant_apart far u (mem_neighbors.mp b).2 g
      have uy : u = y := (mem_insert.mp a).resolve_left ux |> mem_singleton.mp
      subst u
      exact (mem_dual.mp (mem_filter.mp far).1).2.2 g.symm
    have vy : v ≠ y := fun eq => no (eq ▸ e)
    have := third h m ne dx dy e.ne.symm vy
    omega
  have cap := sum_le_sum each
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,smul_eq_mul] at cap
  have := (five_needs h m dx).1
  omega

theorem apart (h : Thin A univ 8) (m : mass A univ = 254) (ne : x ≠ y)
    (no : ¬ A.Adj x y) (dx : (neighborsIn A univ x).card = 5)
    (dy : (neighborsIn A univ y).card = 5) : 12 ≤ (low A).card := by
  have sub : (side A x ∪ side A y) ∪ {x,y} ⊆ low A := by
    refine union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
    intro v i
    simp only [mem_insert,mem_singleton] at i
    rcases i with rfl|rfl <;> apply mem_filter.mpr <;> exact ⟨mem_univ _,by omega⟩
  have size := card_le_card sub
  rw [card_union_of_disjoint (outside no),card_union_of_disjoint (separate h ne dx dy),
    card_pair_eq_two_iff.mpr ne] at size
  have := full_side h m ne no dx dy
  have := full_side h m ne.symm (fun e => no e.symm) dy dx
  omega

end Erdos151.MarkSums.Low127
