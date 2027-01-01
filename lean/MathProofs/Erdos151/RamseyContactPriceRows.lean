import MathProofs.Erdos151.RamseyContactPrices
import MathProofs.Erdos151.RamseyPriceEdges

/-! Reserve the blank contacts in the vertex inequality. The deficit,
coverage and blank neighbor bounds apply to all fourteen types. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.ContactPrices
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

def bill (A : SimpleGraph Point) (L : Point → Label) (x y : Point) :=
  demand (L x).card (LocalPrices.degree A x) (L y).card (LocalPrices.degree A y)

def credit (A : SimpleGraph Point) (L : Point → Label) (x y : Point) :=
  allowance (L x).card (LocalPrices.degree A x) (L y).card

def seen (A : SimpleGraph Point) (L : Point → Label) (x : Point) :=
  zeroWt (L x).card * ∑ y ∈ neighborsIn A univ x, (L y).card

theorem seen_sum (A : SimpleGraph Point) (L : Point → Label) :
    (∑ x, seen A L x) = ∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, (L y).card := by
  simp only [seen,blank,sum_filter,zeroWt,ite_mul,one_mul,zero_mul]

theorem price_row (h : Rows A L) (m : mass A univ = 252) (c : LocalPrices.Covers A L)
    (x : Point) :
    (∑ y ∈ neighborsIn A univ x, credit A L x y) + 578*LocalPrices.degree A x +
        929*(if x ∈ once L then 1 else 0) + 116*seen A L x ≤
      (∑ y ∈ neighborsIn A univ x, bill A L x y) +
        232*gain (L x).card (LocalPrices.degree A x) +
        4791 + 10*zeroWt (L x).card + 185*(L x).card := by
  let p := prices (L x).card (LocalPrices.degree A x)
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
  have b := Nat.mul_le_mul_left p.deficit (LocalPrices.neighbor_deficit h.thin m x)
  have e := Nat.mul_le_mul_left p.marks (c x)
  have lo : 5 ≤ LocalPrices.degree A x := min_five h.thin x
  have hi : LocalPrices.degree A x + (L x).card ≤ 9 := h.degree x
  have t := vertex_table (L x).card (by omega) (LocalPrices.degree A x)
    (h.thin.deg (mem_univ x)) lo hi
  simp only [credit,allowance,bill,demand,seen,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,
    mem_once]
  unfold p at a b e
  simp only [LocalPrices.degree] at a b e t ⊢
  omega

theorem vertex_sum (h : Rows A L) (m : mass A univ = 252) (c : LocalPrices.Covers A L) :
    LocalPrices.total A (credit A L) + 578 * mass A univ + 929 * (once L).card +
        116 * (∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, (L y).card) ≤
      LocalPrices.total A (bill A L) + 232 * gains A L + 34 * 4791 + 10 * (blank L).card +
        185 * (∑ x, (L x).card) := by
  have t := sum_le_sum (s := univ) fun x _ => price_row h m c x
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin,seen_sum] at t
  exact t

end Erdos151.MarkSums.ContactPrices
