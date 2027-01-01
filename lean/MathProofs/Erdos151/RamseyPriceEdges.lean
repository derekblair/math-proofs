import MathProofs.Erdos151.RamseyPriceRows

/-! Add the two orientations of every edge before using the local
bounds. The only separate term is the mass on three-mark labels. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.LocalPrices
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

def total (A : SimpleGraph Point) (f : Point → Point → ℕ) :=
  ∑ x, ∑ y ∈ neighborsIn A univ x, f x y

theorem reverse_sum (A : SimpleGraph Point) (f : Point → Point → ℕ) :
    (∑ x, ∑ y ∈ neighborsIn A univ x, f y x) = total A f := by
  simp only [total,neighborsIn,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [A.adj_comm y x]

theorem triple_sum (A : SimpleGraph Point) (L : Point → Label) :
    (∑ x, ∑ y ∈ neighborsIn A univ x, three (L x).card * three (L y).card) =
      mass A (triples L) := by
  have ind (x : Point) : three (L x).card = if x ∈ triples L then 1 else 0 := by
    simp only [three,mem_triple]
  simp only [← mul_sum]
  simp only [ind,neighbor_sum,ite_mul,one_mul,zero_mul]
  unfold mass
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

private theorem scale (A : SimpleGraph Point) (n : ℕ) (f : Point → Point → ℕ) :
    (∑ x, ∑ y ∈ neighborsIn A univ x, n * f x y) =
      n * (∑ x, ∑ y ∈ neighborsIn A univ x, f x y) := by
  simp only [mul_sum]

set_option maxHeartbeats 800000 in
theorem edge_sum (h : Rows A L) :
    86 * (edgeTotal A L + 2 * fees A L) + total A (bill A L) ≤
      86 * (14 * mass A univ) + total A (credit A L) + 68 * mass A (triples L) := by
  have size (x) : (L x).card ≤ 4 := by
    have := min_five h.thin x
    have := h.degree x
    omega
  have each (x : Point) (_ : x ∈ univ) (y) (i : y ∈ neighborsIn A univ x) :
      172 * (copies (L x ∪ L y).card + charge (L x).card + charge (L y).card) +
          bill A L x y + bill A L y x ≤
        172 * 14 + credit A L x y + credit A L y x +
          136 * (three (L x).card * three (L y).card) := by
    have cap : (L x ∪ L y).card ≤ 6 := by simpa using card_le_univ (L x ∪ L y)
    rw [card_union_of_disjoint (h.apart _ _ (mem_neighbors.mp i).2)] at cap ⊢
    exact edge_table _ (size x) _ (h.thin.deg (mem_univ x)) (min_five h.thin x) (h.degree x)
      _ (size y) _ (h.thin.deg (mem_univ y)) (min_five h.thin y) (h.degree y) cap
  have tally := sum_le_sum fun x m => sum_le_sum (each x m)
  simp only [sum_add_distrib] at tally
  rw [scale A 172 (fun x y => copies (L x ∪ L y).card + charge (L x).card + charge (L y).card),
    scale A 172 (fun _ _ => 14),
    scale A 136 (fun x y => three (L x).card * three (L y).card)] at tally
  rw [reverse_sum A (bill A L),reverse_sum A (credit A L),triple_sum] at tally
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at tally
  rw [charge_flip,fourteen_mass] at tally
  unfold total at tally ⊢
  unfold fees at tally ⊢
  unfold edgeTotal
  omega

theorem vertex_sum (h : Rows A L) (m : mass A univ = 252) (c : Covers A L) :
    total A (credit A L) + 287 * mass A univ + 312 * (once L).card ≤
      total A (bill A L) + 172 * gains A L + 34 * 1927 + 69 * (blank L).card +
        369 * (∑ x, (L x).card) := by
  have t := sum_le_sum (s := univ) fun x _ => price_row h m c x
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at t
  exact t

end Erdos151.MarkSums.LocalPrices
