import MathProofs.Erdos151.RamseySevenPlaces

/-! If a group of three costs six contacts, a blank missing it
forces five contacts on its other nonneighbors. All neighbors of
a blank with a repeated contact must therefore meet the group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenBlanks
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point}

theorem Layout.outside (u : Layout A L a) (j : b ∈ univ.erase a)
    (m : x ∈ blank L) (miss : (neighborsIn A (group L b) x).card = 0)
    (d : (neighborsIn A (blank L) x).card ≤ 2) :
    5 ≤ links A (dual A (blank L) x) (group L b) := by
  obtain ⟨small,ind⟩ := u.rows.private_part b
  have inc : dual A (blank L) x ∪ group L b ⊆ dual A (blank L ∪ group L b) x := by
    intro z i
    rcases mem_union.mp i with v|p
    · obtain ⟨n,ne,no⟩ := mem_dual.mp v
      exact mem_dual.mpr ⟨mem_union_left _ n,ne,no⟩
    refine mem_dual.mpr ⟨mem_union_right _ p,?_,?_⟩
    · rintro rfl
      exact disjoint_left.mp (blank_disjoint L b) m p
    intro e
    exact (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp miss)) ⟨z,mem_neighbors.mpr ⟨p,e⟩⟩
  have low := ((small.away (mem_union_left _ m)).restrict inc).into_maximum
    (u.rest b j) ind ((blank_disjoint L b).mono_left sdiff_subset)
  have := dual_size (G := A) m
  have := u.seven
  unfold links
  omega

theorem Layout.two_cap (u : Layout A L a) (m : x ∈ blank L) :
    (neighborsIn A (blank L) x).card ≤ 2 := by
  have line (z) (i : z ∈ blank L) := u.leaf_line i
  by_contra! high
  have strict := sum_lt_sum line ⟨x,m,by omega⟩
  have sub : leaves A L ⊆ blank L := filter_subset _ _
  rw [sum_const,smul_eq_mul,u.seven,sum_add_distrib,← card_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,u.two_leaves] at strict
  change 7 * 2 < mass A (blank L) + 2 at strict
  have := u.sparse.1
  omega

theorem Layout.repeated (u : Layout A L a) (j : b ∈ univ.erase a)
    (cost : links A (blank L) (group L b) = 6) :
    ∃ z ∈ blank L, 2 ≤ (neighborsIn A (group L b) z).card := by
  by_contra! few
  obtain ⟨z,m,miss⟩ : ∃ z ∈ blank L, (neighborsIn A (group L b) z).card = 0 := by
    by_contra! all
    have each (z) (i : z ∈ blank L) : 1 ≤ (neighborsIn A (group L b) z).card :=
      Nat.one_le_iff_ne_zero.mpr (all z i)
    have := sum_le_sum each
    rw [sum_const,smul_eq_mul,u.seven] at this
    unfold links at cost
    omega
  have deg := u.rows.missing_degree (u.rest b j) m (by omega)
  have size := dual_size (G := A) m
  have := u.seven
  have bound (v) (i : v ∈ dual A (blank L) z) : (neighborsIn A (group L b) v).card ≤ 1 :=
    Nat.le_of_lt_succ (few v (mem_dual.mp i).1)
  have high := sum_le_sum bound
  rw [sum_const,smul_eq_mul,mul_one] at high
  have low := u.outside j m miss (u.two_cap m)
  unfold links at low
  omega

theorem Layout.around (u : Layout A L a) (j : b ∈ univ.erase a)
    (cost : links A (blank L) (group L b) = 6)
    (m : x ∈ blank L) (rep : 2 ≤ (neighborsIn A (group L b) x).card)
    (i : y ∈ neighborsIn A (blank L) x) :
    1 ≤ (neighborsIn A (group L b) y).card := by
  obtain ⟨n,e⟩ := mem_neighbors.mp i
  by_contra! miss
  have low := u.outside j n (by omega) (u.two_cap n)
  have out : x ∉ dual A (blank L) y := fun v => (mem_dual.mp v).2.2 e.symm
  have total := links_mono (G := A) (U := group L b)
    (insert_subset m (show dual A (blank L) y ⊆ blank L from sdiff_subset))
  rw [cost] at total
  unfold links at total low
  rw [sum_insert out] at total
  omega

end Erdos151.MarkSums.SevenBlanks
