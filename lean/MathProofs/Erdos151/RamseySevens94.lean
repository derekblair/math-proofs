import MathProofs.Erdos151.RamseyExcess93Sevens

/-! At excess six the triples send at most 24 edges to the
26 eights. Every eight missed by all triples sees both sevens. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Excess93
open Frozen WalkDeficit TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

def missed (A : SimpleGraph Point) (L : Point → Label) :=
  (univ \ (triples L ∪ sevens A)).filter fun x => (neighborsIn A (triples L) x).card = 0

structure Contacts (A : SimpleGraph Point) (L : Point → Label) : Prop where
  within : 12 ≤ mass A (triples L) + links A (triples L) (sevens A)
  outside : mass A (triples L) + links A (triples L) (sevens A) ≤ 10 + (missed A L).card
  shared : ∀ x ∈ missed A L, ∀ y ∈ sevens A, A.Adj x y

set_option maxHeartbeats 800000 in
theorem contacts (h : Rows A L) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x))
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 74)
    (floor : 40 ≤ ∑ x, (L x).card) : Contacts A L := by
  have eq := sixes_eq h m cuts excess floor
  have two := two_sevens h m cuts excess floor
  have six := (data h m excess).size
  have deg (x) (i : x ∈ triples L) := mem_sixes.mp (eq.symm.subset i)
  have total (x) : (∑ y ∈ neighborsIn A univ x, loss A y) =
      2*(neighborsIn A (triples L) x).card + (neighborsIn A (sevens A) x).card := by
    have each (y) (_ : y ∈ neighborsIn A univ x) :
        loss A y = 2*(if y ∈ sixes A then 1 else 0) + (if y ∈ sevens A then 1 else 0) := by
      have := degrees h m cuts excess y
      simp only [loss,mem_sixes,mem_sevens]
      split_ifs <;> omega
    rw [sum_congr rfl each,sum_add_distrib,← mul_sum,restrict_count,restrict_count,eq]
  have inside := sum_le_sum (s := triples L) fun x i =>
    (show 2 ≤ (neighborsIn A (triples L) x).card + (neighborsIn A (sevens A) x).card by
      have := low_need h.thin m x (by rw [deg x i]; decide)
      have := total x
      omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,six] at inside
  change 6 * 2 ≤ mass A (triples L) + links A (triples L) (sevens A) at inside
  refine ⟨inside,?_,?_⟩
  · let U := triples L ∪ sevens A
    have dis : Disjoint (triples L) (sevens A) := by
      apply disjoint_left.mpr
      intro x i j
      have := deg x i
      have := mem_sevens.mp j
      omega
    have n : U.card = 8 := by unfold U; rw [card_union_of_disjoint dis,six,two]
    have count := sum_le_sum (s := univ \ U) fun x _ =>
      (show 1 ≤ (neighborsIn A (triples L) x).card +
          (if (neighborsIn A (triples L) x).card = 0 then 1 else 0) by split <;> omega)
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),n,card_univ,
      Fintype.card_fin,sum_add_distrib,← card_filter] at count
    change 34 - 8 ≤ links A (univ \ U) (triples L) + (missed A L).card at count
    have whole := sum_congr (s₁ := triples L) rfl deg
    rw [sum_const,smul_eq_mul,six] at whole
    change links A (triples L) univ = 6 * 6 at whole
    have join := links_add (G := A) (U := triples L) (show Disjoint (univ \ U) U from sdiff_disjoint)
    rw [sdiff_union_of_subset (subset_univ U),links_flip A univ,whole,
      links_flip A U (triples L)] at join
    unfold U at join count
    rw [links_split dis,links_self] at join
    omega
  intro x i y j
  have low := (Loss129.need h.thin m cuts x).1
  rw [total x,(mem_filter.mp i).2] at low
  have full : neighborsIn A (sevens A) x = sevens A :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact (mem_neighbors.mp (full.symm.subset j)).2

end Erdos151.MarkSums.Excess93
