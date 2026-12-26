import MathProofs.Erdos151.RamseyFiveTwins

/-! Five blanks, twenty-two singleton labels and thirty-six marks.
The two smaller groups each have three members. Each must spend
at least one degree beyond the pairwise minima on the other groups
or on a nonsingleton, by coverage of the other rows. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

def Frozen.SeesRows (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) :=
  ∀ x i, i ∉ L x → (neighborsIn A (row L i) x).Nonempty

theorem Frozen.Rows.row_space (h : Rows A L) (cover : SeesRows A L) (ne : a ≠ w) :
    links A (blank L) (group L w) + (group L w).card +
      (∑ i ∈ (univ.erase w).erase a, links A (group L w) (group L i)) ≤
        (group L w).card * 8 := by
  let B := (univ.erase w).erase a
  have d : Disjoint (blank L) (row L a) := by
    apply disjoint_left.mpr
    intro x u v
    have m := (mem_filter.mp v).2
    rw [card_eq_zero.mp (mem_filter.mp u).2] at m
    exact notMem_empty _ m
  have dis : Disjoint (blank L ∪ row L a) (B.biUnion (group L)) := by
    apply disjoint_left.mpr
    intro x p q
    obtain ⟨i,t,u⟩ := mem_biUnion.mp q
    rcases mem_union.mp p with m|m
    · exact disjoint_left.mp (blank_disjoint L i) m u
    have r := (mem_filter.mp m).2
    rw [(mem_filter.mp u).2,mem_singleton] at r
    exact (mem_erase.mp t).1 r.symm
  have t := links_mono (G := A) (U := group L w)
    (subset_univ (blank L ∪ row L a ∪ B.biUnion (group L)))
  have part : (↑B : Set (Fin 6)).PairwiseDisjoint (group L) := fun _ _ _ _ p => groups_disjoint p
  rw [links_add dis,links_add d,links_groups part,links_flip A univ,links_flip A (row L a)] at t
  have u := sum_le_sum (s := group L w) fun x _ => h.thin.deg (mem_univ x)
  rw [sum_const,smul_eq_mul] at u
  have each (x) (p : x ∈ group L w) : 1 ≤ (neighborsIn A (row L a) x).card :=
    card_pos.mpr (cover x a (by rw [(mem_filter.mp p).2,mem_singleton]; exact ne))
  have r := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one] at r
  simp_rw [links_flip A (group L w) (group L _)]
  exact (Nat.add_le_add_right (Nat.add_le_add_left r _) _).trans (t.trans u)

def Frozen.rest (w v : Fin 6) := (univ.erase w).erase v

structure Frozen.TwoSmall (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6))
    (w v : Fin 6) : Prop extends Rows A L where
  cover : SeesRows A L
  blanks5 : (blank L).card = 5
  pairs7 : (twice L).card = 7
  two : ∀ x, (L x).card ≤ 2
  lengths : ∀ i, (row L i).card = 6
  ne : w ≠ v
  first : (group L w).card = 3
  second : (group L v).card = 3
  full : ∀ i ∈ rest w v, (group L i).card = 4

variable {v : Fin 6} (h : TwoSmall A L w v)
include h

theorem Frozen.TwoSmall.flip : TwoSmall A L v w := by
  refine ⟨h.toRows,h.cover,h.blanks5,h.pairs7,h.two,h.lengths,h.ne.symm,h.second,h.first,?_⟩
  rw [rest,erase_right_comm]
  exact h.full

theorem Frozen.TwoSmall.vm : v ∈ univ.erase w := mem_erase.mpr ⟨h.ne.symm,mem_univ _⟩

theorem Frozen.TwoSmall.size : (rest w v).card = 4 := by
  rw [rest,card_erase_of_mem h.vm,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem Frozen.TwoSmall.covers : CoversBlanks A L := fun i x m =>
  h.cover x i (by rw [card_eq_zero.mp (mem_filter.mp m).2]; simp)

theorem Frozen.TwoSmall.low : 4 ≤ mass A (blank L) := by
  have t := (edge_bounds 3 (by decide) h.blanks).2
  rw [h.blanks5] at t
  exact t

theorem Frozen.TwoSmall.three : 3 ≤ links A (blank L) (group L w) := by
  have t := h.miss_three h.first
  rw [h.blanks5] at t
  omega

theorem Frozen.TwoSmall.six (i) (m : i ∈ rest w v) : 6 ≤ links A (blank L) (group L i) := by
  have t := h.full_contacts (h.full i m)
  rw [h.blanks5] at t
  omega

theorem Frozen.TwoSmall.full_sum : 24 ≤ ∑ i ∈ rest w v, links A (blank L) (group L i) := by
  have t := sum_le_sum h.six
  rw [sum_const,smul_eq_mul,h.size] at t
  exact t

theorem Frozen.TwoSmall.room :
    mass A (blank L) + links A (blank L) (group L w) + links A (blank L) (group L v) +
      (∑ i ∈ rest w v, links A (blank L) (group L i)) + links A (twice L) (blank L) ≤ 40 := by
  have t := h.blank_space
  rw [h.blanks5,← add_sum_erase _ _ (mem_univ w),← add_sum_erase _ _ h.vm,
    links_flip A (blank L) (twice L)] at t
  unfold rest
  omega

theorem Frozen.TwoSmall.reserve :
    mass A (blank L) + links A (blank L) (group L w) +
      (∑ i ∈ rest w v, links A (blank L) (group L i)) + links A (offRow L v) (blank L) ≤ 35 := by
  have t := h.reserved_off h.covers v
  rw [h.blanks5,← add_sum_erase _ _ h.flip.vm,erase_right_comm] at t
  unfold rest
  omega

theorem Frozen.TwoSmall.many : 4 ≤ (offRow L v).card := by
  have t := off_size L v
  rw [h.pairs7,h.lengths,h.second] at t
  omega

theorem Frozen.TwoSmall.gap (i) (m : i ∈ rest w v) : 2 ≤ links A (group L w) (group L i) := by
  have t := h.pair_edges (mem_erase.mp (mem_erase.mp m).2).1.symm
  rw [h.first,h.full i m] at t
  omega

theorem Frozen.TwoSmall.space :
    links A (blank L) (group L w) + (∑ i ∈ rest w v, links A (group L w) (group L i)) ≤ 21 := by
  have t := h.row_space h.cover h.ne.symm
  rw [h.first] at t
  unfold rest
  omega

end Erdos151
