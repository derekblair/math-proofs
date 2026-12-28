import MathProofs.Erdos151.RamseyPocketSumLinks

/-! The four gaps sum to twice the number of edges left over
after paying for 76 edges and every edge between pair vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen

variable {A : SimpleGraph (Fin 34)} {B : Finset (Fin 34)} {z a : Fin 34}

namespace PocketSum

def score (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z a : Fin 34) :=
  let K := (B.erase z).erase a
  let D := K.biUnion (pocket A B)
  mass A D + 4 * links A (pairsWithin A B z K) D

def gap (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z a : Fin 34) :=
  (score A B z a - 48) / 2

theorem score_eq (p : PairShape A B z) (i : a ∈ B.erase z) :
    score A B z a = 48 + 2 * gap A B z a := by
  have n : ((B.erase z).erase a).card = 3 := by
    rw [card_erase_of_mem i,card_erase_of_mem p.root,p.five]
  have low := p.triple_gap (erase_subset a (B.erase z)) n
  obtain ⟨_,even⟩ := mass_even A (((B.erase z).erase a).biUnion (pocket A B))
  simp only [gap,score]
  omega

theorem total_score (p : PairShape A B z) :
    (∑ a ∈ B.erase z, score A B z a) + 2 * mass A (pairVertices A B z) =
      2 * mass A (others A B z) := by
  let S := privatePart A B z
  let P := pairVertices A B z
  have one (x) (i : x ∈ S) : (neighborsIn A (B.erase z) x).card = 1 := one_center i
  have two (x) (i : x ∈ P) : (neighborsIn A (B.erase z) x).card = 2 := by
    rw [centers_only (show x ∈ others A B z from (mem_filter.mp i).1),p.two x i]
  have four : (B.erase z).card = 4 := by rw [card_erase_of_mem p.root,p.five]
  have ss := sum_links p.thin four one one
  have ps := sum_links p.thin four two one
  have sep : Disjoint S P := sdiff_disjoint
  have all : S ∪ P = others A B z := sdiff_union_of_subset (filter_subset _ _)
  have parts := links_join (G := A) sep
  rw [all,links_flip A S P,← links_self A S] at parts
  have each (a) (i : a ∈ B.erase z) : score A B z a =
      links A (keep A S a) (keep A S a) + 4 * links A (keep A P a) (keep A S a) := by
    simp only [score,keep_private p i,keep_pairs A i,links_self,S,P]
  rw [sum_congr rfl each,sum_add_distrib,← mul_sum]
  change _ + 2 * mass A P = _
  omega

end PocketSum
open PocketSum

theorem PairShape.gap_sum (p : PairShape A B z) :
    152 + mass A (pairVertices A B z) + (∑ a ∈ B.erase z, gap A B z a) =
      mass A (dual A univ z) := by
  have total := total_score p
  rw [sum_congr rfl (fun _ i => score_eq p i),sum_add_distrib,sum_const,
    smul_eq_mul,card_erase_of_mem p.root,p.five,← mul_sum] at total
  have := p.centers.2
  omega

end Erdos151.Frozen
