import MathProofs.Erdos151.RamseyFive128Gain
import MathProofs.Erdos151.RamseyTripleNeighbors

/-! A quad with at most one positive neighbor needs four units of
deficit among its neighbors at 129 edges. Count this deficit together
with the gain on the three triples and the quad. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five129
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

private theorem price : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    let b := 2*(if i = 3 then 1 else 0) + 8*(if i = 4 then 1 else 0)
    let a := gain i d + 2*(if d = 5 then 1 else 0)
    b ≤ a ∧ (i ≤ 2 → b + 24 ≤ a + 3*d + 7*(if i = 2 then 1 else 0)) := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem quad_gain (h : Rows A L) (m : mass A univ = 258) (q : x ∈ quads L)
    (three : (triples L).card = 3)
    (few : (neighborsIn A ((supportOf fun z => extra (L z).card).erase x) x).card ≤ 1) :
    15 ≤ gains A L := by
  let N := neighborsIn A univ x
  let U := supportOf fun z => extra (L z).card
  let D := neighborsIn A (U.erase x) x
  change D.card ≤ 1 at few
  have line (y : Point) (j : y ∈ univ) :
      2*(if y ∈ triples L then 1 else 0) + 8*(if y ∈ quads L then 1 else 0) +
          24*(if y ∈ N then 1 else 0) ≤
        gain (L y).card (neighborsIn A univ y).card +
          2*(if (neighborsIn A univ y).card = 5 then 1 else 0) +
          3*(if y ∈ N then (neighborsIn A univ y).card else 0) +
          7*(if y ∈ D then 1 else 0) := by
    have table := price (L y).card (by have := h.degree y; have := min_five h.thin y; omega)
      _ (h.thin.deg j) (min_five h.thin y) (h.degree y)
    have eq : y ∈ quads L ↔ (L y).card = 4 := by simp [quads]
    simp only [mem_triple,eq]
    by_cases i : y ∈ N
    · have small := quad_neighbor h q i
      have matchD : y ∈ D ↔ (L y).card = 2 := by
        obtain ⟨_,e⟩ := mem_neighbors.mp i
        constructor
        · intro u
          have pos : 0 < (L y).card - 1 :=
            (mem_filter.mp (mem_erase.mp (mem_neighbors.mp u).1).2).2
          omega
        intro two
        have u : y ∈ U := mem_filter.mpr ⟨j,show 0 < (L y).card - 1 by omega⟩
        exact mem_neighbors.mpr ⟨mem_erase.mpr ⟨e.ne.symm,u⟩,e⟩
      simp only [if_pos i,matchD,mul_one]
      exact table.2 small
    simp only [if_neg i,mul_zero,add_zero]
    exact table.1.trans (Nat.le_add_right _ _)
  have total := sum_le_sum line
  simp only [sum_add_distrib,← mul_sum,← card_filter,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at total
  have f := FivePacking.at_most_two (F := univ.filter fun z =>
    (neighborsIn A univ z).card = 5) h.thin (by omega) (fun _ i => (mem_filter.mp i).2)
  have size : N.card = 5 := quad_degree h q
  have need := quad_rowsum h q
  change 186 + 2 * (∑ z ∈ N, (neighborsIn A univ z).card) ≤ mass A univ at need
  have := card_pos.mpr (show (quads L).Nonempty from ⟨x,q⟩)
  unfold gains
  omega

end Erdos151.MarkSums.Five129
