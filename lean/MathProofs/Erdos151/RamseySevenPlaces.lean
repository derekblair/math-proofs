import MathProofs.Erdos151.RamseySevenMass

/-! At six blank edges there are exactly two leaves, adjacent to
one another. Count the other blanks spending eight degrees on
blanks and private vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenBlanks
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point}

theorem Layout.leaf_line (u : Layout A L a) (m : x ∈ blank L) :
    2 ≤ (neighborsIn A (blank L) x).card + (if x ∈ leaves A L then 1 else 0) := by
  have := u.degrees m
  simp only [mem_leaf,m,true_and]
  split <;> omega

theorem Layout.two_leaves (u : Layout A L a) : (leaves A L).card = 2 := by
  have line (z) (m : z ∈ blank L) := u.leaf_line m
  have low := sum_le_sum line
  have sub : leaves A L ⊆ blank L := filter_subset _ _
  rw [sum_const,smul_eq_mul,u.seven,sum_add_distrib,← card_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub] at low
  change 7 * 2 ≤ mass A (blank L) + (leaves A L).card at low
  have := u.few_leaves
  have := u.sparse.1
  omega

theorem Layout.separate (u : Layout A L a) (m : x ∈ blank L) (out : x ∉ leaves A L) :
    Disjoint (leaves A L) (neighborsIn A (blank L) x) := by
  apply disjoint_left.mpr
  intro y i j
  obtain ⟨v,p,w,q,ne⟩ := one_lt_card.mp (show 1 < (leaves A L).card by rw [u.two_leaves]; omega)
  obtain ⟨z,k,d⟩ : ∃ z ∈ leaves A L, y ≠ z := by
    by_cases e : y = v
    · exact ⟨w,q,e.symm ▸ ne⟩
    exact ⟨v,p,e⟩
  have hit := u.leaf_pair i k d
  have one := (mem_leaf.mp i).2
  have same : x = z := card_le_one_iff.mp one.le
    (mem_neighbors.mpr ⟨m,(mem_neighbors.mp j).2.symm⟩)
    (mem_neighbors.mpr ⟨(mem_leaf.mp k).1,hit⟩)
  exact out (same.symm ▸ k)

def spent (A : SimpleGraph Point) (L : Point → Label) :=
  (blank L).filter fun z => z ∉ leaves A L ∧
    (neighborsIn A (blank L) z).card + (neighborsIn A (once L) z).card = 8

theorem Layout.spending (u : Layout A L a) :
    links A (blank L) (once L) ≤ 39 + (spent A L).card := by
  have line (z) (m : z ∈ blank L) :
      (neighborsIn A (blank L) z).card + (neighborsIn A (once L) z).card ≤
        7 + (if z ∈ leaves A L then 1 else 0) + (if z ∈ spent A L then 1 else 0) := by
    have := u.room m
    by_cases i : z ∈ leaves A L
    · rw [if_pos i]
      omega
    by_cases eq : (neighborsIn A (blank L) z).card + (neighborsIn A (once L) z).card = 8
    · rw [if_pos (show z ∈ spent A L from mem_filter.mpr ⟨m,i,eq⟩)]
      omega
    omega
  have total := sum_le_sum line
  have sub : leaves A L ⊆ blank L := filter_subset _ _
  have inc : spent A L ⊆ blank L := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,u.seven,
    ← card_filter,← card_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,inter_eq_right.mpr inc,u.two_leaves] at total
  change mass A (blank L) + links A (blank L) (once L) ≤
    7 * 7 + 2 + (spent A L).card at total
  have := u.sparse.1
  omega

theorem Layout.spent_hits (u : Layout A L a) (i : x ∈ spent A L) :
    (neighborsIn A (blank L) x).card = 2 ∧
      ∀ j, (neighborsIn A (group L j) x).card = 1 := by
  obtain ⟨m,out,eq⟩ := mem_filter.mp i
  have ne : (neighborsIn A (blank L) x).card ≠ 1 := fun e => out (mem_leaf.mpr ⟨m,e⟩)
  have := u.degrees m
  have all := u.six_hits m (by omega) eq
  have count := private_sum A L x
  rw [sum_congr rfl (fun j _ => all j),sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at count
  exact ⟨by omega,all⟩

end Erdos151.MarkSums.SevenBlanks
