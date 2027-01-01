import MathProofs.Erdos151.RamseySevenMiss

/-! A repeated contact at cost six accounts for all contacts
together with the two leaves and the two adjacent blanks.
Every nonleaf spending all eight places must be adjacent to it. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenBlanks
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point}

theorem Layout.forced (u : Layout A L a) (j : b ∈ univ.erase a)
    (cost : links A (blank L) (group L b) = 6) :
    ∃ v ∈ blank L, 2 ≤ (neighborsIn A (group L b) v).card ∧
      spent A L ⊆ neighborsIn A (blank L) v := by
  obtain ⟨v,m,rep⟩ := u.repeated j cost
  have out : v ∉ leaves A L := by
    intro i
    have := (u.leaf i).2 b j
    omega
  have deg : (neighborsIn A (blank L) v).card = 2 := by
    have ne : (neighborsIn A (blank L) v).card ≠ 1 := fun e => out (mem_leaf.mpr ⟨m,e⟩)
    have := u.two_cap m
    have := u.degrees m
    omega
  let S := leaves A L ∪ neighborsIn A (blank L) v
  have sub : S ⊆ blank L := union_subset (filter_subset _ _) (filter_subset _ _)
  have size : S.card = 4 := by
    unfold S
    rw [card_union_of_disjoint (u.separate m out),u.two_leaves,deg]
  have avoid : v ∉ S := by
    intro i
    exact (mem_neighbors.mp ((mem_union.mp i).resolve_left out)).2.ne rfl
  have line (w) (i : w ∈ S) : 1 ≤ (neighborsIn A (group L b) w).card := by
    rcases mem_union.mp i with l|n
    · exact ((u.leaf l).2 b j).ge
    exact u.around j cost m rep n
  have low := sum_le_sum line
  rw [sum_const,smul_eq_mul,mul_one,size] at low
  refine ⟨v,m,rep,?_⟩
  intro z i
  obtain ⟨n,away,_⟩ := mem_filter.mp i
  have one := (u.spent_hits i).2 b
  by_contra no
  have outz : z ∉ insert v S := by
    intro k
    rcases mem_insert.mp k with rfl|k
    · omega
    exact no ((mem_union.mp k).resolve_left away)
  have total := links_mono (G := A) (U := group L b) (insert_subset n (insert_subset m sub))
  rw [cost,links,sum_insert outz,sum_insert avoid] at total
  omega

theorem Layout.limit (u : Layout A L a) :
    (∑ i ∈ univ.erase a, links A (blank L) (group L i)) ≤ 31 := by
  have := group_split A L a
  have := u.full_cost
  have few := u.sparse.1
  by_cases tight : ∃ i ∈ univ.erase a, links A (blank L) (group L i) = 6
  · obtain ⟨i,j,cost⟩ := tight
    obtain ⟨v,m,_,sub⟩ := u.forced j cost
    have := (card_le_card sub).trans (u.two_cap m)
    have := u.spending
    omega
  push Not at tight
  have each (i) (j : i ∈ univ.erase a) : 7 ≤ links A (blank L) (group L i) := by
    have := tight i j
    have := u.six_cost (by omega) i j
    omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,rest_size] at total
  have cap := u.rows.blank_space
  rw [u.seven,group_sum] at cap
  omega

theorem Layout.pair (u : Layout A L a) :
    ∃ v ∈ blank L, ∃ w ∈ blank L, v ≠ w ∧ ¬ A.Adj v w ∧
      ∀ i ∈ univ.erase a, links A (blank L) (group L i) = 6 →
        2 ≤ (neighborsIn A (group L i) v).card ∨ 2 ≤ (neighborsIn A (group L i) w).card := by
  have := u.spending
  have := u.sparse.2
  obtain ⟨z,s⟩ := card_pos.mp (show 0 < (spent A L).card by omega)
  have m := (mem_filter.mp s).1
  obtain ⟨v,w,ne,eq⟩ := card_eq_two.mp (u.spent_hits s).1
  have p : v ∈ neighborsIn A (blank L) z := by rw [eq]; simp
  have q : w ∈ neighborsIn A (blank L) z := by rw [eq]; simp
  obtain ⟨n,e⟩ := mem_neighbors.mp p
  obtain ⟨r,f⟩ := mem_neighbors.mp q
  refine ⟨v,n,w,r,ne,u.rows.blanks.tf m n r e f,?_⟩
  intro i j cost
  obtain ⟨y,k,rep,sub⟩ := u.forced j cost
  have hit : y ∈ neighborsIn A (blank L) z := mem_neighbors.mpr ⟨k,(mem_neighbors.mp (sub s)).2.symm⟩
  rw [eq,mem_insert,mem_singleton] at hit
  rcases hit with rfl|rfl
  · exact .inl rep
  exact .inr rep

end Erdos151.MarkSums.SevenBlanks
