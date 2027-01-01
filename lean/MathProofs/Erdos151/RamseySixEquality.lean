import MathProofs.Erdos151.RamseySixDeficit
import MathProofs.Erdos151.RamseySixWeight

/-! At 41 incidences and 127 edges the gain estimate can hold
only with a perfect matching on six triples and a silent double.
With a quad, equality would require adjacent silent doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem count_large (h : Rows A L) :
    (∑ z, (L z).card) + 2*(blank L).card + (once L).card =
      68 + (triples L).card + 2*(quads L).card := by
  have each (z : Point) (_ : z ∈ univ) :
      (L z).card + 2*zeroWt (L z).card + (if z ∈ once L then 1 else 0) =
        2 + (if z ∈ triples L then 1 else 0) + 2*(if z ∈ quads L then 1 else 0) := by
    have := h.degree z
    have := min_five h.thin z
    simp only [zeroWt,mem_once,mem_triple,quads,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have total := sum_congr rfl each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  exact total

theorem quiet_marks (p : SixBudget A L) (no : blankLoad A L = 0) (i : x ∈ twice L) :
    L x ⊆ smallMarks L := by
  have two : (L x).card = 2 := (mem_filter.mp i).2
  have le := single_le_sum (f := fun y => (neighborsIn A (blank L) y).card * extra (L y).card)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  unfold blankLoad at no
  rw [no,two,show extra 2 = 1 by rfl,mul_one] at le
  obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp two
  obtain ⟨u,v,_⟩ := p.miss ne lab (Nat.eq_zero_of_le_zero le)
  rw [lab]
  exact insert_subset (mem_filter.mpr ⟨mem_univ _,u⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,v⟩))

theorem quiet_mass (p : SixBudget A L) (no : blankLoad A L = 0) : mass A (twice L) = 0 := by
  apply links_independent
  intro x y i j e
  have le := card_le_card (union_subset (quiet_marks p no i) (quiet_marks p no j))
  rw [card_union_of_disjoint (p.apart _ _ e),(mem_filter.mp i).2,(mem_filter.mp j).2,
    three_small p] at le
  omega

theorem equality41 (p : SixBudget A L) (m : mass A univ = 254)
    (s : (∑ z, (L z).card) = 41)
    (need : 36 + 4*(quads L).card + blankLoad A L ≤ weighted A (fun z => extra (L z).card)) :
    (quads L).card = 0 ∧ (twice L).card = 1 ∧ (triples L).card = 6 ∧
      mass A (triples L) = 6 ∧ blankLoad A L = 0 ∧
      weighted A (fun z => extra (L z).card) ≤ 36 := by
  have q := quad_charge p.toRows (by omega)
  have d := exact_doubles p.toRows
  have t := count_large p.toRows
  rw [m,s,p.six,p.count] at q
  rw [s,p.six,p.count] at d t
  have few : (quads L).card ≤ 1 := by omega
  have upper := weight_upper p few
  obtain ⟨bound,cost⟩ := matching_sum p
  have cap := LowPairs.mass_bound p.thin.tf (twice L)
  by_cases zero : (quads L).card = 0
  · have one : (twice L).card = 1 := by omega
    rw [one] at cost cap
    norm_num at cap
    omega
  have two : (twice L).card = 2 := by omega
  rw [two] at cost cap
  norm_num at cap
  have no : blankLoad A L = 0 := by omega
  have := quiet_mass p no
  omega

end Erdos151.MarkSums.SixBlanks
