import MathProofs.Erdos151.RamseySeparateTriples

/-! For six doubles an overlap of the two sides costs too much mass
on deletion. If one double is missed, equality in the mass bound
would require degree at least three at each of the five others. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.DoubleSides

variable {A : SimpleGraph Point} {D : Finset Point} {x y : Point} {i j : ℕ}

theorem six_delete (tf : TriangleFreeOn A univ) (size : D.card = 6)
    {v : Point} (d : v ∈ D) : mass A D ≤ 12 + 2*(neighborsIn A D v).card := by
  have cap := LowPairs.mass_bound tf (D.erase v)
  rw [card_erase_of_mem d,size] at cap
  have cut := mass_erase A d
  have same : @Finset.erase (Fin 34) (fun a b => Classical.propDecidable (a = b))
      D v = D.erase v := by ext; simp only [mem_erase]
  rw [same] at cut
  omega

theorem six_separate (h : Thin A univ 8) (size : D.card = 6)
    (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7) (ne : x ≠ y)
    (out : x ∉ D) (out' : y ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5+i) (dy : (neighborsIn A univ y).card ≤ 5+j) :
    4*((neighborsIn A D x).card+(neighborsIn A D y).card) + mass A D < 38+4*(i+j) := by
  by_contra! need
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  let Z := D \ (B ∪ C)
  have sub : B ∪ C ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have small : (B ∩ C).card ≤ i+j := by
    have inc : B ∩ C ⊆ label A univ x y := fun _ m => mem_label.mpr
      ⟨mem_univ _,(mem_neighbors.mp (mem_inter.mp m).1).2,(mem_neighbors.mp (mem_inter.mp m).2).2⟩
    have := card_le_card inc
    have := LowPairs.common h ne dx dy (by omega)
    omega
  have count : Z.card + (B ∪ C).card = D.card := card_sdiff_add_card_eq_card sub
  have split := card_union_add_card_inter B C
  change 38+4*(i+j) ≤ 4*(B.card+C.card)+mass A D at need
  by_cases hit : 0 < (B ∩ C).card
  · obtain ⟨v,m⟩ := card_pos.mp hit
    obtain ⟨a,b⟩ := mem_inter.mp m
    have inc : neighborsIn A D v ⊆ Z := by
      intro z u
      obtain ⟨p,e⟩ := mem_neighbors.mp u
      exact mem_sdiff.mpr ⟨p,fun t => (mem_union.mp t).elim
        (fun r => side_ind h.tf D x a r e) (fun r => side_ind h.tf D y b r e)⟩
    have := six_delete h.tf size (mem_neighbors.mp a).1
    have := card_le_card inc
    omega
  have cap := LowPairs.mass_bound h.tf D
  rw [size] at cap
  have sx := side_sum h low out dx
  have sy := side_sum h low out' dy
  rw [size] at sx sy
  change links A B D ≤ (6-B.card)*(2+i) at sx
  change links A C D ≤ (6-C.card)*(2+j) at sy
  by_cases sharp : mass A D = 18
  · have lo (z) (m : z ∈ D) : 3 ≤ (neighborsIn A D z).card := by
      have := six_delete h.tf size m
      omega
    have nx := sum_le_sum (s := B) fun z m => lo z (mem_neighbors.mp m).1
    have ny := sum_le_sum (s := C) fun z m => lo z (mem_neighbors.mp m).1
    rw [sum_const,smul_eq_mul] at nx ny
    change B.card * 3 ≤ links A B D at nx
    change C.card * 3 ≤ links A C D at ny
    have fees : i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 := by omega
    rcases fees with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a] at sx <;> rw [b] at sy <;> omega
  have eq : B ∪ C = D := eq_of_subset_of_card_le sub (by omega)
  have total := union_links A B C D
  rw [eq,links_self] at total
  rw [show i = 0 by omega] at sx
  rw [show j = 0 by omega] at sy
  omega

end Erdos151.MarkSums.DoubleSides
