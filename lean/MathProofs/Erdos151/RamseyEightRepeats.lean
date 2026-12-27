import MathProofs.Erdos151.RamseyEightPrivate
import MathProofs.Erdos151.RamseySevenLimit

/-! With eight blanks, a private group of three forces a repeated contact.
A blank of internal degree two misses at most two members of any group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.EightBlanks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

/-- Without repeated contacts to this group, a private vertex can
join all its blank neighbors to the rest of the group. -/
theorem private_neighbors (h : Rows A L) {a : Fin 6}
    (few : ∀ x ∈ blank L, (neighborsIn A (group L a) x).card < 2)
    (z : Point) (m : z ∈ group L a) :
    (neighborsIn A (blank L) z).card + (group L a).card ≤ 5 := by
  obtain ⟨small,ind⟩ := h.private_part a
  have sub : neighborsIn A (blank L) z ⊆ blank L := filter_subset _ _
  have free : Independent A (neighborsIn A (blank L) z) :=
    (neighbors_independent h.thin.tf (mem_univ z)).subset
      (filter_subset_filter (A.Adj z) (subset_univ (blank L)))
  have no (x) (u : x ∈ neighborsIn A (blank L) z) (y) (v : y ∈ (group L a).erase z) :
      ¬ A.Adj x y := by
    intro e
    obtain ⟨b,f⟩ := mem_neighbors.mp u
    obtain ⟨ne,i⟩ := mem_erase.mp v
    exact (not_le.mpr (few x b)) (one_lt_card.mpr
      ⟨y,mem_neighbors.mpr ⟨i,e⟩,z,mem_neighbors.mpr ⟨m,f.symm⟩,ne⟩)
  have cap := small.cap _ (union_subset_union sub (erase_subset z (group L a)))
    (free.combine (ind.subset (erase_subset _ _)) no)
  have dis := ((blank_disjoint L a).mono_left sub).mono_right (erase_subset z _)
  rw [card_union_of_disjoint dis,card_erase_of_mem m] at cap
  omega

theorem repeat_three (h : Rows A L) (eight : (blank L).card = 8) {a : Fin 6}
    (three : (group L a).card = 3) :
    ∃ x ∈ blank L, 2 ≤ (neighborsIn A (group L a) x).card := by
  by_contra! few
  have bound (z) (m : z ∈ group L a) : (neighborsIn A (blank L) z).card ≤ 2 := by
    have := private_neighbors h few z m
    omega
  have total := sum_le_sum bound
  rw [sum_const,smul_eq_mul,three] at total
  have cost := h.eight_line eight a
  rw [links_flip,three,links] at cost
  omega

theorem five_outside (h : Rows A L) (a : Fin 6) {x : Point} (m : x ∈ blank L)
    (outside : (dual A (blank L) x).card = 5) :
    (group L a).card ≤ (neighborsIn A (group L a) x).card + 2 := by
  let B := dual A (blank L) x
  let P := group L a \ neighborsIn A (group L a) x
  have sub : B ⊆ blank L := sdiff_subset
  have grp : P ⊆ group L a := sdiff_subset
  have dis := ((blank_disjoint L a).mono_left sub).mono_right grp
  have five : B.card = 5 := outside
  have size : P.card + (neighborsIn A (group L a) x).card = (group L a).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  by_contra! bad
  obtain ⟨small,ind⟩ := h.private_part a
  have inc : B ∪ P ⊆ dual A (blank L ∪ group L a) x := by
    intro y u
    rcases mem_union.mp u with b|p
    · obtain ⟨v,d,n⟩ := mem_dual.mp b
      exact mem_dual.mpr ⟨mem_union_left _ v,d,n⟩
    refine mem_dual.mpr ⟨mem_union_right _ (grp p),?_,?_⟩
    · rintro rfl
      exact disjoint_left.mp (blank_disjoint L a) m (grp p)
    · exact fun e => (mem_sdiff.mp p).2 (mem_neighbors.mpr ⟨grp p,e⟩)
  have cut : Thin A (B ∪ P) 3 := (small.away (mem_union_left _ m)).restrict inc
  have need (y) (u : y ∈ P) : 2 ≤ (neighborsIn A (B ∪ P) y).card := by
    have j : y ∈ B ∪ P := mem_union_right _ u
    have low := (edge_bounds 2 (by decide) (cut.away j)).1
    change (dual A (B ∪ P) y).card < 6 at low
    have eq := dual_size (G := A) j
    rw [card_union_of_disjoint dis] at eq
    omega
  have lower := sum_le_sum need
  rw [sum_const,smul_eq_mul] at lower
  change P.card * 2 ≤ links A P (B ∪ P) at lower
  rw [links_split dis,links_independent (ind.subset grp),links_flip] at lower
  have upper := sum_le_sum (s := B) fun y u => cut.deg (mem_union_left _ u)
  rw [sum_const,smul_eq_mul,five] at upper
  change links A B (B ∪ P) ≤ 5 * 3 at upper
  rw [links_split dis,links_self] at upper
  have floor : 2 * edgeFloor 2 B.card ≤ mass A B :=
    (edge_bounds 2 (by decide) (h.blanks.away m)).2
  rw [five] at floor
  change 10 ≤ mass A B at floor
  omega

theorem low_hits (h : Rows A L) (eight : (blank L).card = 8) (a : Fin 6)
    {x : Point} (m : x ∈ blank L) (two : (neighborsIn A (blank L) x).card = 2) :
    (group L a).card ≤ (neighborsIn A (group L a) x).card + 2 :=
  five_outside h a m (by have := dual_size (G := A) m; omega)

end Erdos151.MarkSums.EightBlanks
