import MathProofs.Erdos151.RamseyOppositeShape
import MathProofs.Erdos151.RamseyOutsideIncidence

/-! Four independent triples miss at least fourteen eights.
Adding back the four triples would violate the independence cap. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

theorem six_mass (p : Five A L) :
    ((sixes A).card = 5 ∧ mass A (sixes A) = 6) ∨
    ((sixes A).card = 6 ∧ mass A (sixes A) = 12) := by
  rcases p.distribution with n|q
  · have eq := eq_of_subset_of_card_le p.sub (n.le.trans p.size.ge)
    exact .inl ⟨n,by rw [← eq,p.three_edges]⟩
  obtain ⟨y,i,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (triples L).card < (sixes A).card by rw [p.size,q.six]; decide)
  have dis : Disjoint {y} (triples L) := disjoint_singleton_left.mpr out
  have eq : {y} ∪ triples L = sixes A := eq_of_subset_of_card_le
    (union_subset (singleton_subset_iff.mpr i) p.sub)
    (by rw [card_union_of_disjoint dis,card_singleton,p.size,q.six] <;> omega)
  have cap := LowPairs.mass_bound p.rows.thin.tf {y}
  rw [card_singleton] at cap
  have split := links_join (G := A) dis
  rw [eq,p.three_edges,links,sum_singleton] at split
  have : (neighborsIn A (triples L) y).card ≤ (neighborsIn A (sixes A) y).card :=
    card_le_card (filter_subset_filter _ p.sub)
  have := q.at_six i
  have := q.twelve
  exact .inr ⟨q.six,by omega⟩

theorem no_four (p : Five A L) {I : Finset Point} (sub : I ⊆ triples L)
    (ind : Independent A I) (four : I.card = 4) : False := by
  let U := sixes A ∪ sevens A
  have inc := sub.trans p.sub
  have dis : Disjoint (sixes A) (sevens A) := by
    apply disjoint_left.mpr
    intro x i j
    have := mem_sixes.mp i
    have := mem_sevens.mp j
    omega
  have each (x) (i : x ∈ I) :
      (neighborsIn A (univ \ U) x).card ≤ (neighborsIn A (sixes A) x).card := by
    have per (y) (_ : y ∈ neighborsIn A univ x) :
        loss A y + (if y ∈ univ \ U then 1 else 0) ≤ 1 + (if y ∈ sixes A then 1 else 0) := by
      have := p.floor y
      simp only [loss,U,mem_sdiff,mem_union,mem_univ,true_and,mem_sixes,mem_sevens]
      split_ifs <;> omega
    have t := sum_le_sum per
    rw [sum_add_distrib,sum_add_distrib,restrict_count,restrict_count,
      sum_const,smul_eq_mul,mem_sixes.mp (inc i)] at t
    have := p.triple (sub i)
    omega
  have count := p.rows.thin.outside_incidence (by decide) (subset_univ U)
    (inc.trans (show sixes A ⊆ U from subset_union_left)) ind
  rw [four,show cutoff (8-4) = 14 by decide,card_sdiff_of_subset (subset_univ U),
    card_univ,Fintype.card_fin,show U.card = _ from card_union_of_disjoint dis] at count
  have prod : (∑ x ∈ I, (neighborsIn A (univ \ U) x).card) ≤ links A I (sixes A) :=
    sum_le_sum each
  have sep : Disjoint I (sixes A \ I) := Disjoint.symm sdiff_disjoint
  have eq : I ∪ (sixes A \ I) = sixes A := by rw [union_comm,sdiff_union_of_subset inc]
  have split := links_join (G := A) sep
  rw [eq] at split
  have cut := links_split (G := A) (U := I) sep
  rw [eq,links_independent ind] at cut
  have := (degree_counts p.rows.thin p.edges p.floor).2
  rcases p.six_mass with h|h <;> omega

end Erdos151.MarkSums.WalkDeficit.Five
