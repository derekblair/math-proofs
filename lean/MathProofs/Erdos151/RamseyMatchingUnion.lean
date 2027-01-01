import MathProofs.Erdos151.RamseyMatchingCopies

/-! If the two doubles have a common triple neighbor, the union
of their triple neighborhoods is independent. Count the vertices
outside that union and then the isolates in the intersection. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {d f : Point}

private theorem independent_matching (p : FiveMatching A L) {B : Finset Point}
    (sub : B ⊆ triples L) (ind : Independent A B) :
    mass A (triples L) ≤ 2*(5 - B.card) := by
  let T := triples L
  have dis : Disjoint (T \ B) B := sdiff_disjoint
  have deg := six_matching p.budget p.two.ge
  have pay := sum_le_sum (s := T \ B) fun x i => deg x (mem_sdiff.mp i).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,p.five,mul_one] at pay
  change links A (T \ B) T ≤ _ at pay
  have a := links_join (G := A) dis
  have b := links_split (G := A) (U := T \ B) dis
  rw [sdiff_union_of_subset sub] at a
  rw [sdiff_union_of_subset sub,links_self] at b
  have zero : mass A B = 0 := links_independent ind
  omega

theorem FiveMatching.no_share (p : FiveMatching A L)
    (a : d ∈ twice L) (b : f ∈ twice L) (ne : d ≠ f) (pair : twice L = {d,f}) :
    Disjoint (neighborsIn A (triples L) d) (neighborsIn A (triples L) f) := by
  let B := neighborsIn A (triples L) d
  let C := neighborsIn A (triples L) f
  have sub : B ∪ C ⊆ triples L := union_subset (filter_subset _ _) (filter_subset _ _)
  have h := p.budget.toRows
  apply disjoint_left.mpr
  intro z i j
  have hit (x) (r : x ∈ B ∪ C) : ∃ y ∈ twice L, A.Adj x y ∧ A.Adj z y := by
    rcases mem_union.mp r with u|u
    · exact ⟨d,a,(mem_neighbors.mp u).2.symm,(mem_neighbors.mp i).2.symm⟩
    exact ⟨f,b,(mem_neighbors.mp u).2.symm,(mem_neighbors.mp j).2.symm⟩
  have ind : Independent A (B ∪ C) := by
    intro x y u v e
    obtain ⟨r,m,g,k⟩ := hit x u
    obtain ⟨s,n,l,w⟩ := hit y v
    have dis := opposite_doubles h (sub u) (sub v) e g l
    have bound := card_le_card (union_subset (near_triple h k) (near_triple h w))
    rw [card_union_of_disjoint dis,show (L r).card = 2 from (mem_filter.mp m).2,
      show (L s).card = 2 from (mem_filter.mp n).2,
      other_three (mem_triple.mp (mem_neighbors.mp i).1)] at bound
    omega
  have cost := p.need
  have bound := LowPairs.mass_bound h.thin.tf (twice L)
  rw [p.two] at bound
  have eq : links A (triples L) (twice L) = B.card + C.card := by
    rw [links_flip,links,pair,sum_pair ne]
  have := independent_matching p sub ind
  have := card_le_card sub
  have := card_union_add_card_inter B C
  have := p.five
  have := p.limit
  have two : 2 ≤ (B ∩ C).card := by omega
  obtain ⟨cap,iso⟩ := p.shared_limit a b ne two
  have inc : B ∩ C ⊆ triples L := fun _ u => (mem_neighbors.mp (mem_inter.mp u).1).1
  have zero : (∑ x ∈ B ∩ C, (neighborsIn A (triples L) x).card) = 0 := sum_eq_zero iso
  have sum := sum_sdiff (f := fun x => (neighborsIn A (triples L) x).card) inc
  rw [zero,add_zero] at sum
  have pay := sum_le_sum (s := triples L \ (B ∩ C)) fun x u =>
    six_matching p.budget p.two.ge x (mem_sdiff.mp u).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset inc,mul_one] at pay
  rw [sum,p.five] at pay
  change mass A (triples L) ≤ 5 - (B ∩ C).card at pay
  omega

end Erdos151.MarkSums.TripleBlocks
