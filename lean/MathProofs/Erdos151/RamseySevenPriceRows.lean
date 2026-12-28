import MathProofs.Erdos151.RamseySevenPrices

/-! The first comparison uses the rounded deficit on the neighbors.
For the second, two degree-five neighbors would share their center,
contradicting the common-neighbor bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenPrices
open Frozen
open LocalPrices (degree)

variable {A : SimpleGraph Point} {L : Point → Label}

def selected (A : SimpleGraph Point) (L : Point → Label) :=
  univ.filter fun x => (L x).card = 2 ∧ degree A x = 7

theorem mem_selected {x : Point} :
    x ∈ selected A L ↔ (L x).card = 2 ∧ degree A x = 7 := by simp [selected]

theorem few_fives (h : Thin A univ 8) (x : Point) :
    (∑ y ∈ neighborsIn A univ x, five (degree A y)) ≤ 1 := by
  unfold five
  rw [← card_filter]
  apply card_le_one_iff.mpr
  intro y z i j
  by_contra ne
  obtain ⟨u,a⟩ := mem_filter.mp i
  obtain ⟨v,b⟩ := mem_filter.mp j
  have small := LowPairs.common h ne (i := 5) (j := 5) a.le b.le (by decide)
  have pos := card_pos.mpr (show (label A univ y z).Nonempty from
    ⟨x,mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp u).2.symm,(mem_neighbors.mp v).2.symm⟩⟩)
  omega

def bill (b : Bool) (A : SimpleGraph Point) (L : Point → Label) (x y : Point) :=
  demand b (L x).card (degree A x) (L y).card (degree A y)

def credit (b : Bool) (A : SimpleGraph Point) (L : Point → Label) (x y : Point) :=
  allowance b (L x).card (degree A x) (L y).card (degree A y)

set_option maxHeartbeats 800000 in
theorem price_row (b : Bool) (h : Rows A L) (m : mass A univ = 252)
    (c : LocalPrices.Covers A L) (x : Point) (small : (L x).card ≤ 2) :
    (∑ y ∈ neighborsIn A univ x, credit b A L x y) + (if b then 24 else 102)*degree A x +
        (if b then 274 else 56)*zeroWt (L x).card +
        (if b then 202 else 0)*(if x ∈ once L then 1 else 0) +
        (if b then 46 else 0)*(if x ∈ selected A L then 1 else 0) ≤
      (∑ y ∈ neighborsIn A univ x, bill b A L x y) + factor b * gain (L x).card (degree A x) +
        (if b then 340 else 761) + (if b then 0 else 4)*(if x ∈ once L then 1 else 0) +
        (if b then 0 else 64)*(if x ∈ selected A L then 1 else 0) := by
  let p := rates b (L x).card (degree A x)
  have few : (∑ y ∈ neighborsIn A univ x, zeroWt (L y).card) ≤ 3 := by
    have eq : (neighborsIn A univ x).filter (fun y => (L y).card = 0) =
        neighborsIn A (blank L) x := by
      ext y
      simp only [mem_filter,mem_neighbors,blank,mem_univ,true_and,and_comm]
    unfold zeroWt
    rw [← card_filter,eq]
    exact h.blanks.cap _ (filter_subset _ _) ((neighbors_independent h.thin.tf (mem_univ x)).subset
      (filter_subset_filter _ (subset_univ _)))
  have a := Nat.mul_le_mul_left p.blanks few
  have d := Nat.mul_le_mul_left p.deficit (LocalPrices.neighbor_deficit h.thin m x)
  have e := Nat.mul_le_mul_left p.marks (c x)
  have r := Nat.mul_le_mul_left p.rounding (rounded_row_lower h.thin m x (mem_univ _))
  have f := Nat.mul_le_mul_left p.fives (few_fives h.thin x)
  have t := vertex_table b _ small (degree A x) (h.thin.deg (mem_univ x))
    (min_five h.thin x) (h.degree x)
  simp only [credit,allowance,bill,demand,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,
    mem_once,mem_selected]
  unfold p at a d e r f
  simp only [degree,seven] at a d e r f t ⊢
  omega

theorem vertex_sum (b : Bool) (h : Rows A L) (m : mass A univ = 252)
    (c : LocalPrices.Covers A L) (small : ∀ x, (L x).card ≤ 2) :
    LocalPrices.total A (credit b A L) + (if b then 24 else 102)*mass A univ +
        (if b then 274 else 56)*(blank L).card + (if b then 202 else 0)*(once L).card +
        (if b then 46 else 0)*(selected A L).card ≤
      LocalPrices.total A (bill b A L) + factor b * gains A L + 34*(if b then 340 else 761) +
        (if b then 0 else 4)*(once L).card + (if b then 0 else 64)*(selected A L).card := by
  have t := sum_le_sum (s := univ) fun x _ => price_row b h m c x (small x)
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at t
  exact t

end Erdos151.MarkSums.SevenPrices
