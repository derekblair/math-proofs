import MathProofs.Erdos151.RamseyFiveExtraGain
import MathProofs.Erdos151.RamseyQuadSlots

/-! At 128 edges with five blanks and 23 private vertices, a quad
can have only one positive neighbor. Charge its other neighbors'
missing degrees to the gain, keeping the two degree-five discounts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five128
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

private theorem gain_table : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    let b := 2*i + 4*zeroWt i + 2*(if i = 1 then 1 else 0) + 4*(if i = 4 then 1 else 0)
    let a := gain i d + 4 + 2*(if d = 5 then 1 else 0)
    b ≤ a ∧ (i ≤ 2 → b + 24 ≤ a + 3*d + 7*(if i = 2 then 1 else 0)) := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem quad_gain (h : Rows A L) (m : mass A univ = 256)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ z, (L z).card) = 40)
    (q : x ∈ quads L) : 18 ≤ gains A L ∧ weighted A (fun z => extra (L z).card) ≤ 38 := by
  let N := neighborsIn A univ x
  let U := supportOf fun z => extra (L z).card
  let D := neighborsIn A (U.erase x) x
  have four : (L x).card = 4 := (mem_filter.mp q).2
  have cap := private_bound h (L x)
  rw [four] at cap
  obtain ⟨slots,w⟩ := quad_weight_count h four
  rw [extra_weight,s,t] at w
  have few : D.card ≤ 1 := by
    change (once L).card + 2 * D.card ≤ privateSum L (L x) + 10 at slots
    omega
  change 2 * weighted A (fun y => extra (L y).card) ≤ 64 + 12 * D.card at w
  refine ⟨?_,by omega⟩
  have line (y : Point) (j : y ∈ univ) :
      2*(L y).card + 4*zeroWt (L y).card + 2*(if y ∈ once L then 1 else 0) +
          4*(if y ∈ quads L then 1 else 0) + 24*(if y ∈ N then 1 else 0) ≤
        gain (L y).card (neighborsIn A univ y).card + 4 +
          2*(if (neighborsIn A univ y).card = 5 then 1 else 0) +
          3*(if y ∈ N then (neighborsIn A univ y).card else 0) +
          7*(if y ∈ D then 1 else 0) := by
    have table := gain_table (L y).card (by have := h.degree y; have := min_five h.thin y; omega)
      _ (h.thin.deg j) (min_five h.thin y) (h.degree y)
    have eq : y ∈ quads L ↔ (L y).card = 4 := by simp [quads]
    simp only [mem_once,eq]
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
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have f := FivePacking.at_most_two (F := univ.filter fun z =>
    (neighborsIn A univ z).card = 5) h.thin (by omega) (fun _ i => (mem_filter.mp i).2)
  have size : N.card = 5 := quad_degree h q
  have need := quad_rowsum h q
  change 186 + 2 * (∑ z ∈ N, (neighborsIn A univ z).card) ≤ mass A univ at need
  have := card_pos.mpr (show (quads L).Nonempty from ⟨x,q⟩)
  unfold gains
  omega

theorem small_labels (h : Rows A L) (m : mass A univ = 256)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ z, (L z).card) = 40)
    (need : 4 + 2*(blankLoad A L + gains A L) ≤ weighted A (fun z => extra (L z).card)) :
    12 ≤ gains A L ∧ ∀ z, (L z).card ≤ 3 := by
  have charge := excess_charge h (by omega)
  have lower := (packed_gain h (by omega)).2
  rw [LowPairs.extra_support,t,p] at lower
  refine ⟨by omega,?_⟩
  intro z
  by_contra! big
  have := h.degree z
  have := min_five h.thin z
  have q : z ∈ quads L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have := quad_gain h m t p s q
  omega

end Erdos151.MarkSums.Five128
