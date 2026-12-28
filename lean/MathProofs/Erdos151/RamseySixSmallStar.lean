import MathProofs.Erdos151.RamseyHighSixLimits

/-! With just three edges on the triples, the demand at every triple
must be tight. A three-leaf star would exceed it at the center. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point} {K : Label}

namespace Profile

theorem center_cost (p : HighSix.Profile A L) (i : x ∈ triples L)
    (three : 3 ≤ (neighborsIn A (triples L) x).card) :
    30 < 2*mass A (triples L) + links A (triples L) (twice L) := by
  have s := sum_lt_sum (s := triples L) (fun _ m => p.demand m) ⟨x,i,by omega⟩
  rw [sum_const,smul_eq_mul,p.six,sum_add_distrib,← mul_sum] at s
  exact s

theorem no_star (p : HighSix.Profile A L) (k : K.card = 3)
    (left : (cls L K).card = 3) (right : (cls L (other K)).card = 1)
    (rest : triples L \ block L K = {x,y}) (no : ¬ A.Adj x y) : False := by
  obtain ⟨c,eq⟩ := card_eq_one.mp right
  have i : c ∈ cls L (other K) := by rw [eq]; exact mem_singleton_self _
  have t : c ∈ triples L := block_sub k (mem_union_right _ i)
  have cap := card_le_card (opposite_class p.rows (other_three k) i)
  rw [other_other,left] at cap
  let R := (triples L).erase c
  have out {a b} (u : a ∈ R) (v : b ∈ R) (e : A.Adj a b) : a ∈ ({x,y} : Finset Point) := by
    rw [← rest]
    obtain ⟨na,ta⟩ := mem_erase.mp u
    obtain ⟨nb,tb⟩ := mem_erase.mp v
    refine mem_sdiff.mpr ⟨ta,?_⟩
    intro m
    rcases mem_union.mp m with l|r
    · have h := opposite_class p.rows k l (mem_neighbors.mpr ⟨tb,e⟩)
      rw [eq,mem_singleton] at h
      exact nb h
    rw [eq,mem_singleton] at r
    exact na r
  have ind : Independent A R := by
    intro a b u v e
    have h := out u v e
    have g := out v u e.symm
    simp only [mem_insert,mem_singleton] at h g
    rcases h with rfl|rfl <;> rcases g with rfl|rfl <;>
      first | exact e.ne rfl | exact no e | exact no e.symm
  have zero : mass A R = 0 := links_independent ind
  have total := mass_erase A t
  rw [zero] at total
  have := p.costs.2
  have := p.center_cost t (by omega)
  have := p.contact_costs.2
  omega

end Profile
end Erdos151.MarkSums.HighSix
