import MathProofs.Erdos151.RamseyHighSixProfile

/-! Compare the demand on the triples with the demand off both
classes. A small mass on the triples leaves very few edges on doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Profile

theorem low (p : HighSix.Profile A L) (i : x ∈ triples L) :
    (neighborsIn A univ x).card ≤ 6 := by
  have := p.rows.degree x
  rw [mem_triple.mp i] at this
  omega

theorem demand (p : HighSix.Profile A L) (i : x ∈ triples L) :
    5 ≤ 2*(neighborsIn A (triples L) x).card + (neighborsIn A (twice L) x).card := by
  have := p.need x
  rw [mem_triple.mp i] at this
  omega

theorem contact_costs (p : HighSix.Profile A L) :
    30 ≤ 2*mass A (triples L) + links A (triples L) (twice L) ∧
    2*mass A (triples L) + 3*links A (triples L) (twice L) + mass A (twice L) ≤ 68 := by
  have a := sum_le_sum (s := triples L) fun _ i => p.demand i
  rw [sum_const,smul_eq_mul,p.six,sum_add_distrib,← mul_sum] at a
  change 6*5 ≤ 2*mass A (triples L) + links A (triples L) (twice L) at a
  let S := univ \ (triples L ∪ twice L)
  have dis : Disjoint (triples L) (twice L) := by
    apply disjoint_left.mpr
    intro z i j
    have := mem_triple.mp i
    have := mem_two.mp j
    omega
  have sep : Disjoint S (triples L ∪ twice L) := sdiff_disjoint
  have whole : S ∪ (triples L ∪ twice L) = univ := sdiff_union_of_subset (subset_univ _)
  have size : S.card = 20 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_union_of_disjoint dis,p.six,p.eight]
  have b := sum_le_sum (s := S) fun y _ => p.outer y
  rw [sum_const,smul_eq_mul,size,sum_add_distrib,← mul_sum] at b
  change 20*3 ≤ 2*links A S (triples L) + links A S (twice L) at b
  have left := sum_le_sum (s := triples L) fun _ i => p.low i
  rw [sum_const,smul_eq_mul,p.six] at left
  change links A (triples L) univ ≤ 6*6 at left
  have right := sum_le_sum (s := twice L) fun z i =>
    show (neighborsIn A univ z).card ≤ 7 by
      have := p.rows.degree z
      rw [mem_two.mp i] at this
      omega
  rw [sum_const,smul_eq_mul,p.eight] at right
  change links A (twice L) univ ≤ 8*7 at right
  have u := links_add (G := A) (U := triples L) sep
  have v := links_add (G := A) (U := twice L) sep
  rw [whole,links_add dis,links_self,links_flip A (twice L),links_flip A univ] at u
  rw [whole,links_add dis,links_self,links_flip A univ] at v
  exact ⟨a,by omega⟩

theorem costs (p : HighSix.Profile A L) :
    30 ≤ 2*mass A (triples L) + links A (triples L) (twice L) ∧
    22 + mass A (twice L) ≤ 4*mass A (triples L) := by
  obtain ⟨low,high⟩ := p.contact_costs
  exact ⟨low,by omega⟩

theorem two_hits (p : HighSix.Profile A L) (few : mass A (triples L) ≤ 6)
    (i : x ∈ twice L) : 2 ≤ (neighborsIn A (triples L) x).card := by
  have := p.costs.2
  have := mass_erase A i
  have := p.need x
  have := mem_two.mp i
  omega

end Profile

end Erdos151.MarkSums.HighSix
