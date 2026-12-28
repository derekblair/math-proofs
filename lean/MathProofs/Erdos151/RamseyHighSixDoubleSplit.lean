import MathProofs.Erdos151.RamseyHighSixMatching

/-! A double meeting three matched triples separates all double labels into two sides. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Full
theorem popular (p : HighSix.Profile A L) (few : mass A (triples L) ≤ 6) :
    ∃ x ∈ twice L, 3 ≤ (neighborsIn A (triples L) x).card := by
  by_contra! no
  have t := sum_le_sum (s := twice L) fun x i => Nat.le_of_lt_succ (no x i)
  rw [sum_const,smul_eq_mul,p.eight] at t
  change links A (twice L) (triples L) ≤ 8*2 at t
  rw [links_flip] at t
  have := p.costs.1
  omega

theorem double_split (p : Full A L) (small : ∀ x ∈ triples L, (block L (L x)).card ≤ 3)
    (i : x ∈ twice L) (three : 3 ≤ (neighborsIn A (triples L) x).card)
    (j : y ∈ twice L) : OnSide (L y) (L x) := by
  by_cases sub : L y ⊆ other (L x)
  · exact .inr sub
  obtain ⟨a,v,w⟩ := not_subset.mp sub
  have u : a ∈ L x := by simpa using w
  obtain ⟨one,inj⟩ := p.matching small
  let S := (triples L).filter fun z => a ∉ L z
  have inc {d : Point} (h : a ∈ L d) : neighborsIn A (triples L) d ⊆ S := by
    intro z m
    obtain ⟨t,e⟩ := mem_neighbors.mp m
    exact mem_filter.mpr ⟨t,fun b => disjoint_left.mp (p.rows.apart _ _ e) h b⟩
  have eq := eq_of_subset_of_card_le (inc u) ((missing p.toProfile one a).trans three)
  let U := other (L x ∪ L y)
  have both (z) (m : z ∈ neighborsIn A (triples L) y) : L z ⊆ U := by
    have n : z ∈ neighborsIn A (triples L) x := by rw [eq]; exact inc v m
    intro b h
    exact mem_other.mpr fun t => (mem_union.mp t).elim
      (mem_other.mp (near_triple p.rows (mem_neighbors.mp n).2 h))
      (mem_other.mp (near_triple p.rows (mem_neighbors.mp m).2 h))
  obtain ⟨z,r,t,s,ne⟩ := one_lt_card.mp (p.toProfile.two_hits (p.small_mass small) j)
  have high : 4 ≤ U.card := by
    by_contra! low
    have m := (mem_neighbors.mp r).1
    have n := (mem_neighbors.mp s).1
    have f := eq_of_subset_of_card_le (both z r) (by rw [mem_triple.mp m]; omega)
    have g := eq_of_subset_of_card_le (both t s) (by rw [mem_triple.mp n]; omega)
    exact ne (inj z m t n (f.trans g.symm))
  rw [show U = univ \ (L x ∪ L y) from rfl,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin] at high
  have same := eq_of_subset_of_card_le (show L x ⊆ L x ∪ L y from subset_union_left)
    (by rw [mem_two.mp i]; omega)
  exact .inl (by rw [same]; exact subset_union_right)

end Full

end Erdos151.MarkSums.HighSix
