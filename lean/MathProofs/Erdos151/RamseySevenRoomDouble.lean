import MathProofs.Erdos151.RamseySevenRoomSparse

/-! The double must see a blank, and all such neighbors miss
the same private group of three. Deleting the unique neighbor
leaves six blanks needing twenty-four degrees where only twenty-three fit. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenRoom
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point} {z : Point}

theorem Tight.no_double (u : Tight A L a) (cover : CoversBlanks A L)
    (ne : a ≠ b) (lab : L z = {a,b}) (big : 3 ≤ (group L b).card) : False := by
  have full := u.full
  have seven := u.seven
  obtain ⟨w,j⟩ : (neighborsIn A (blank L) z).Nonempty := by
    by_contra no
    have := (u.rows.silent_cost ne lab (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp no))).1
    omega
  obtain ⟨m,e⟩ := mem_neighbors.mp j
  obtain ⟨two,pos,_,three⟩ := u.hit cover ne lab big m e
  have sub : neighborsIn A (blank L) z ⊆ missed A L b := by
    intro x i
    obtain ⟨n,f⟩ := mem_neighbors.mp i
    exact (u.hit cover ne lab big n f).2.2.1
  have bound := missed_bound u.rows sub ((neighbors_independent u.rows.thin.tf (mem_univ z)).subset
    (filter_subset_filter _ (subset_univ (blank L))))
  have no (x) (i : x ∈ (blank L).erase w) (f : A.Adj z x) : False :=
    (mem_erase.mp i).1 (card_le_one_iff.mp (show (neighborsIn A (blank L) z).card ≤ 1 by omega)
      (mem_neighbors.mpr ⟨(mem_erase.mp i).2,f⟩) j)
  have r := u.rows.lower ne lab (erase_subset w _) no
  have dis := (disjoint_union_right.mpr ⟨blank_disjoint L a,blank_disjoint L b⟩).mono_left
    (erase_subset w _)
  have ab := groups_disjoint (L := L) ne
  have each (x) (i : x ∈ (blank L).erase w) :
      4 ≤ (neighborsIn A ((blank L).erase w ∪ (group L a ∪ group L b)) x).card := by
    have v := mem_union_left (group L a ∪ group L b) i
    have := (r.away v).excludes (ramsey_four _)
    have q := dual_size (G := A) v
    rw [card_union_of_disjoint dis,card_union_of_disjoint ab,card_erase_of_mem m] at q
    omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_erase_of_mem m,seven] at total
  change (7-1)*4 ≤ links A ((blank L).erase w) _ at total
  rw [links_split dis,links_split ab,links_self] at total
  have cut := mass_erase A m
  have same : @Finset.erase Point (fun a b => Classical.propDecidable (a = b))
      (blank L) w = (blank L).erase w := by ext; simp only [mem_erase]
  rw [same] at cut
  have left := u.ten
  have right := u.six three
  unfold links at left right total
  rw [← add_sum_erase _ _ m] at left right
  have := u.mass_eq
  omega

theorem double_limit (h : Rows A L) (cover : CoversBlanks A L)
    (seven : (blank L).card = 7) (eighteen : (once L).card = 18)
    (places : ∀ x ∈ blank L,
      (neighborsIn A (blank L) x).card + (neighborsIn A (once L) x).card ≤ 7)
    (ne : a ≠ b) (lab : L z = {a,b}) :
    (group L a).card + (group L b).card ≤ 6 := by
  by_contra! high
  have := h.private_cap a
  have := h.private_cap b
  by_cases full : (group L a).card = 4
  · have u : Room A L a := ⟨h,seven,eighteen,full,places⟩
    exact u.tight.no_double cover ne lab (by omega)
  have u : Room A L b := ⟨h,seven,eighteen,by omega,places⟩
  exact u.tight.no_double cover ne.symm (lab.trans (pair_comm a b)) (by omega)

end Erdos151.MarkSums.SevenRoom
