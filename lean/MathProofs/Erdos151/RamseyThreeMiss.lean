import MathProofs.Erdos151.RamseySpareMiss

/-! Three doubles suffice for uniqueness. Each triple with just one
triple neighbor needs two spare units, at least one from a double. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

theorem Seven127.all_others (p : Seven127 A L) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) (j : y ∈ twice L)
    (ne : x ≠ y) : A.Adj x y :=
  (p.exhaust big miss).2 y ne.symm (double_spare p.rows (mem_filter.mp j).2)

theorem Seven127.leaf_double (p : Seven127 A L) (many : 3 ≤ (twice L).card)
    (i : x ∈ triples L) (one : (neighborsIn A (triples L) x).card = 1) :
    ∃ d ∈ twice L, A.Adj x d := by
  by_contra! no
  have dis : Disjoint (twice L) (neighborsIn A univ x) :=
    disjoint_left.mpr fun d j k => no d j (mem_neighbors.mp k).2
  have pay := sum_le_sum (s := twice L) fun z j =>
    double_spare p.rows (show (L z).card = 2 from (mem_filter.mp j).2)
  rw [sum_const,smul_eq_mul,mul_one] at pay
  have cap := sum_le_sum_of_subset (f := spare A L)
    (subset_univ (twice L ∪ neighborsIn A univ x))
  rw [sum_union dis,p.budget] at cap
  have need := spare_row p.rows p.edge x
  rw [one,mem_triple.mp i] at need
  omega

theorem Seven127.unique (p : Seven127 A L) (many : 3 ≤ (twice L).card) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty)
    (large : 2 ≤ (L y).card) (no : ¬ (neighborsIn A (triples L) y).Nonempty) : x = y := by
  exact unique_miss p.rows p.small (fun h m j n => p.all_others h m j n) many big miss large no

end Erdos151.MarkSums.TripleBlocks
