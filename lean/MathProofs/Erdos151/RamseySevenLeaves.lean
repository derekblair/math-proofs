import MathProofs.Erdos151.RamseySevenGroups

/-! The five other nonneighbors of a leaf have minimum degree two.
A leaf uses every remaining place to meet the six private groups. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenBlanks
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point}

def leaves (A : SimpleGraph Point) (L : Point → Label) :=
  (blank L).filter fun z => (neighborsIn A (blank L) z).card = 1

theorem mem_leaf : x ∈ leaves A L ↔
    x ∈ blank L ∧ (neighborsIn A (blank L) x).card = 1 := mem_filter

theorem Layout.leaf_pair (u : Layout A L a) (i : x ∈ leaves A L)
    (j : y ∈ leaves A L) (ne : x ≠ y) : A.Adj x y := by
  obtain ⟨m,d⟩ := mem_leaf.mp i
  obtain ⟨n,e⟩ := mem_leaf.mp j
  have size := dual_size (G := A) m
  have := u.seven
  by_contra no
  have two := five_degree (u.rows.blanks.away m) (by omega) (mem_dual.mpr ⟨n,ne.symm,no⟩)
  have sub : neighborsIn A (dual A (blank L) x) y ⊆ neighborsIn A (blank L) y :=
    filter_subset_filter _ sdiff_subset
  have := card_le_card sub
  omega

theorem Layout.few_leaves (u : Layout A L a) : (leaves A L).card ≤ 2 := by
  by_contra! many
  have sub : leaves A L ⊆ blank L := filter_subset _ _
  obtain ⟨I,i,two,ind⟩ := pair_of_three (u.rows.blanks.restrict sub).tf (by omega)
  obtain ⟨v,m,w,n,ne⟩ := one_lt_card.mp (show 1 < I.card by omega)
  exact ind m n (u.leaf_pair (i m) (i n) ne)

theorem Layout.leaf (u : Layout A L a) (i : x ∈ leaves A L) :
    (neighborsIn A (group L a) x).card = 2 ∧
      ∀ j ∈ univ.erase a, (neighborsIn A (group L j) x).card = 1 := by
  obtain ⟨m,d⟩ := mem_leaf.mp i
  have size : (dual A (blank L) x).card = 5 := by
    have := dual_size (G := A) m
    have := u.seven
    omega
  have two := five_outside u.rows a m size
  have := u.full
  have each (j) (v : j ∈ univ.erase a) : 1 ≤ (neighborsIn A (group L j) x).card := by
    have := five_outside u.rows j m size
    have := u.rest j v
    omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at total
  have eq := private_sum A L x
  rw [← add_sum_erase _ _ (mem_univ a)] at eq
  have := u.room x
  refine ⟨by omega,?_⟩
  intro j v
  by_contra ne
  have strict := sum_lt_sum each ⟨j,v,lt_of_le_of_ne (each j v) ne.symm⟩
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at strict
  omega

theorem Layout.six_hits (u : Layout A L a) (m : x ∈ blank L)
    (d : 2 ≤ (neighborsIn A (blank L) x).card)
    (sat : (neighborsIn A (blank L) x).card + (neighborsIn A (once L) x).card = 8) :
    (neighborsIn A (blank L) x).card = 2 ∧
      ∀ j, (neighborsIn A (group L j) x).card = 1 := by
  have each (j : Fin 6) (_ : j ∈ univ) := u.busy m sat j
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,private_sum] at total
  refine ⟨by omega,?_⟩
  intro j
  by_contra ne
  have strict := sum_lt_sum each ⟨j,mem_univ _,lt_of_le_of_ne (u.busy m sat j) ne.symm⟩
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,private_sum] at strict
  omega

theorem Layout.payment (u : Layout A L a) (m : x ∈ blank L) :
    2 * (neighborsIn A (blank L) x).card + (neighborsIn A (once L) x).card +
      (neighborsIn A (group L a) x).card ≤ 11 := by
  have := u.degrees m
  have := u.room x
  have := group_degree u.rows m a
  by_cases one : (neighborsIn A (blank L) x).card = 1
  · have := (u.leaf (mem_leaf.mpr ⟨m,one⟩)).1
    omega
  by_cases sat : (neighborsIn A (blank L) x).card + (neighborsIn A (once L) x).card = 8
  · obtain ⟨two,eq⟩ := u.six_hits m (by omega) sat
    have := eq a
    omega
  omega

end Erdos151.MarkSums.SevenBlanks
