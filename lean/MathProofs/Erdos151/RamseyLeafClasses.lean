import MathProofs.Erdos151.RamseyLeafFifteen
import MathProofs.Erdos151.RamseyOppositeEndpoint

/-! Separate the sixes and sevens in a triple neighborhood.
The possible extra six can meet at most one end of an edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

abbrev ns (A : SimpleGraph Point) (x : Point) := (neighborsIn A (sixes A) x).card
abbrev hitsR (A : SimpleGraph Point) (x : Point) := neighborsIn A (sevens A) x
abbrev hitsE (A : SimpleGraph Point) (x : Point) :=
  neighborsIn A (univ \ (sixes A ∪ sevens A)) x

theorem six_contacts (p : Five A L) (i : x ∈ sixes A) :
    ns A x + (hitsR A x).card + (hitsE A x).card = 6 ∧
    6 ≤ 2 * ns A x + (hitsR A x).card := by
  have per (y) (_ : y ∈ neighborsIn A univ x) :
      (if y ∈ sixes A then 1 else 0) + (if y ∈ sevens A then 1 else 0) +
        (if y ∈ univ \ (sixes A ∪ sevens A) then 1 else 0) = 1 := by
    simp only [mem_sdiff,mem_union,mem_univ,true_and,mem_sixes,mem_sevens]
    split_ifs <;> omega
  have cost (y) (_ : y ∈ neighborsIn A univ x) :
      loss A y = 2*(if y ∈ sixes A then 1 else 0) + (if y ∈ sevens A then 1 else 0) := by
    have := p.floor y
    simp only [loss,mem_sixes,mem_sevens]
    split_ifs <;> omega
  have t := p.row x
  rw [if_pos (mem_low.mpr (mem_sixes.mp i).le),mem_sixes.mp i,
    sum_congr rfl cost,sum_add_distrib,← mul_sum,restrict_count,restrict_count] at t
  have eq := sum_congr (s₁ := neighborsIn A univ x) rfl per
  rw [sum_add_distrib,sum_add_distrib,restrict_count,restrict_count,restrict_count,
    sum_const,smul_eq_mul,mul_one,mem_sixes.mp i] at eq
  exact ⟨eq,by unfold ns hitsR; omega⟩

theorem apart_neighbors (h : Thin A univ 8) (e : A.Adj x y) (U : Finset Point) :
    Disjoint (neighborsIn A U x) (neighborsIn A U y) :=
  disjoint_left.mpr fun w i j => h.tf (mem_univ _) (mem_univ _) (mem_univ w) e
    (mem_neighbors.mp i).2 (mem_neighbors.mp j).2

abbrev nt (A : SimpleGraph Point) (L : Point → Label) (x : Point) :=
  (neighborsIn A (triples L) x).card

theorem more (p : Five A L) (x : Point) :
    ns A x = nt A L x + (neighborsIn A (sixes A \ triples L) x).card := by
  have eq : neighborsIn A (sixes A \ triples L) x =
      neighborsIn A (sixes A) x \ neighborsIn A (triples L) x := by
    ext
    simp only [mem_neighbors,mem_sdiff]
    tauto
  have sub : neighborsIn A (triples L) x ⊆ neighborsIn A (sixes A) x :=
    filter_subset_filter _ p.sub
  rw [eq,add_comm]
  exact (card_sdiff_add_card_eq_card sub).symm

theorem extra_one (p : Five A L) (x : Point) :
    nt A L x ≤ ns A x ∧ ns A x + 5 ≤ nt A L x + (sixes A).card := by
  have t := card_le_card (show neighborsIn A (sixes A \ triples L) x ⊆
    sixes A \ triples L from filter_subset _ _)
  have n := card_sdiff_add_card_eq_card p.sub
  rw [p.size] at n
  rw [p.more x]
  constructor <;> omega

theorem extra_edge (p : Five A L) (e : A.Adj x y) :
    ns A x + ns A y + 5 ≤ nt A L x + nt A L y + (sixes A).card := by
  let D := sixes A \ triples L
  have t := card_le_card (show neighborsIn A D x ∪ neighborsIn A D y ⊆ D from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint (apart_neighbors p.rows.thin e D)] at t
  have n := card_sdiff_add_card_eq_card p.sub
  rw [p.size] at n
  rw [p.more x,p.more y]
  unfold D at t
  omega

end Erdos151.MarkSums.WalkDeficit.Five
