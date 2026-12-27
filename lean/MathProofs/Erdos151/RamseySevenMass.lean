import MathProofs.Erdos151.RamseySevenLeaves

/-! Charging the full group twice leaves only the minimum six
edges on the blanks. At eight edges all smaller groups would
meet every blank of degree two, blocking a necessary repeat. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenBlanks
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point}

theorem rest_size (a : Fin 6) : (univ.erase a).card = 5 := by
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem group_split (A : SimpleGraph Point) (L : Point → Label) (a : Fin 6) :
    links A (blank L) (group L a) + (∑ b ∈ univ.erase a, links A (blank L) (group L b)) =
      links A (blank L) (once L) := by
  rw [← group_sum,← add_sum_erase _ _ (mem_univ a)]

theorem Layout.full_cost (u : Layout A L a) : 10 ≤ links A (blank L) (group L a) := by
  have := u.rows.full_contacts u.full
  rw [u.seven] at this
  omega

theorem Layout.middle (u : Layout A L a) :
    ∃ z ∈ blank L, (neighborsIn A (blank L) z).card = 2 ∧
      2 ≤ (neighborsIn A (group L a) z).card := by
  by_contra! no
  have each (z) (m : z ∈ blank L) :
      (neighborsIn A (group L a) z).card ≤ 1 + (if z ∈ leaves A L then 1 else 0) := by
    by_cases i : z ∈ leaves A L
    · rw [if_pos i]
      have := (u.leaf i).1
      omega
    rw [if_neg i]
    have ne : (neighborsIn A (blank L) z).card ≠ 1 := fun e => i (mem_leaf.mpr ⟨m,e⟩)
    have := group_degree u.rows m a
    have := u.degrees m
    by_cases two : (neighborsIn A (blank L) z).card = 2
    · have := no z m two
      omega
    omega
  have total := sum_le_sum each
  have sub : leaves A L ⊆ blank L := filter_subset _ _
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,u.seven] at total
  have := u.few_leaves
  have cost := u.full_cost
  unfold links at cost
  omega

theorem Layout.extra (u : Layout A L a) :
    26 ≤ ∑ b ∈ univ.erase a, links A (blank L) (group L b) := by
  obtain ⟨z,m,two,big⟩ := u.middle
  have miss : ∃ b ∈ univ.erase a, (neighborsIn A (group L b) z).card = 0 := by
    by_contra! all
    have each (b) (j : b ∈ univ.erase a) : 1 ≤ (neighborsIn A (group L b) z).card :=
      Nat.one_le_iff_ne_zero.mpr (all b j)
    have low := sum_le_sum each
    rw [sum_const,smul_eq_mul,rest_size] at low
    have eq := private_sum A L z
    rw [← add_sum_erase _ _ (mem_univ a)] at eq
    have := u.room z
    omega
  obtain ⟨b,j,zero⟩ := miss
  have each (i) (v : i ∈ univ.erase a) : 5 ≤ links A (blank L) (group L i) := by
    have := u.rows.miss_three (u.rest i v)
    have := u.seven
    omega
  have more := u.rows.missing_degree (u.rest b j) m (by omega)
  have := u.seven
  have strict := sum_lt_sum each ⟨b,j,by omega⟩
  rw [sum_const,smul_eq_mul,rest_size] at strict
  omega

theorem Layout.six_cost (u : Layout A L a) (few : mass A (blank L) < 16)
    (i : Fin 6) (j : i ∈ univ.erase a) : 6 ≤ links A (blank L) (group L i) := by
  have := seven_sparse_line u.rows u.seven few i
  rw [u.rest i j] at this
  omega

theorem Layout.sparse (u : Layout A L a) :
    mass A (blank L) = 12 ∧ 40 ≤ links A (blank L) (once L) := by
  have total := sum_le_sum (s := blank L) fun _ m => u.payment m
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,u.seven] at total
  change 2 * mass A (blank L) + links A (blank L) (once L) +
    links A (blank L) (group L a) ≤ 7 * 11 at total
  have := group_split A L a
  have := u.full_cost
  have := u.extra
  have few : mass A (blank L) < 16 := by omega
  have low := sum_le_sum (u.six_cost few)
  rw [sum_const,smul_eq_mul,rest_size] at low
  have floor := (edge_bounds 3 (by decide) u.rows.blanks).2
  rw [u.seven] at floor
  change 12 ≤ mass A (blank L) at floor
  obtain ⟨_,even⟩ := mass_even A (blank L)
  omega

end Erdos151.MarkSums.SevenBlanks
