import MathProofs.Erdos151.RamseySevenPriceRows

/-! Both tables count edges among blanks. The second table also
retains the edges on the degree-seven doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenPrices
open Frozen
open LocalPrices (degree)

variable {A : SimpleGraph Point} {L : Point → Label}

theorem selected_mass (A : SimpleGraph Point) (L : Point → Label) :
    (∑ x, ∑ y ∈ neighborsIn A univ x,
      seven (L x).card (degree A x) * seven (L y).card (degree A y)) =
      mass A (selected A L) := by
  have ind (x : Point) :
      seven (L x).card (degree A x) = if x ∈ selected A L then 1 else 0 := by
    simp only [seven,mem_selected]
  have row (x : Point) : (∑ y ∈ neighborsIn A univ x, if y ∈ selected A L then 1 else 0) =
      (neighborsIn A (selected A L) x).card := by
    have eq : (neighborsIn A univ x).filter (· ∈ selected A L) =
        neighborsIn A (selected A L) x := by
      ext y
      simp only [mem_filter,mem_neighbors,mem_univ,true_and,and_comm]
    rw [← card_filter,eq]
  simp only [← mul_sum]
  simp only [ind,row,ite_mul,one_mul,zero_mul]
  unfold mass
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

private theorem scale (A : SimpleGraph Point) (n : ℕ) (f : Point → Point → ℕ) :
    (∑ x, ∑ y ∈ neighborsIn A univ x, n * f x y) =
      n * (∑ x, ∑ y ∈ neighborsIn A univ x, f x y) := by
  simp only [mul_sum]

set_option maxHeartbeats 1200000 in
theorem edge_sum (b : Bool) (h : Rows A L) (small : ∀ x, (L x).card ≤ 2) :
    factor b * (edgeTotal A L + 2 * fees A L) + 2 * LocalPrices.total A (bill b A L) ≤
      factor b * (14 * mass A univ) + 2 * LocalPrices.total A (credit b A L) +
        factor b * mass A (blank L) + correction b * mass A (selected A L) := by
  have each (x : Point) (_ : x ∈ univ) (y) (i : y ∈ neighborsIn A univ x) :
      factor b * (copies (L x ∪ L y).card + charge (L x).card + charge (L y).card) +
          bill b A L x y + bill b A L y x ≤
        factor b * 14 + credit b A L x y + credit b A L y x +
          factor b * (zeroWt (L x).card * zeroWt (L y).card) +
          correction b * (seven (L x).card (degree A x) * seven (L y).card (degree A y)) := by
    rw [card_union_of_disjoint (h.apart _ _ (mem_neighbors.mp i).2)]
    exact edge_table b _ (small x) _ (h.thin.deg (mem_univ x)) (min_five h.thin x) (h.degree x)
      _ (small y) _ (h.thin.deg (mem_univ y)) (min_five h.thin y) (h.degree y)
  have tally := sum_le_sum fun x m => sum_le_sum (each x m)
  simp only [sum_add_distrib] at tally
  rw [scale A (factor b) (fun x y => copies (L x ∪ L y).card + charge (L x).card + charge (L y).card),
    scale A (factor b) (fun _ _ => 14),
    scale A (factor b) (fun x y => zeroWt (L x).card * zeroWt (L y).card),
    scale A (correction b) (fun x y => seven (L x).card (degree A x) * seven (L y).card (degree A y))] at tally
  have blanks := blank_mass A L
  unfold weighted at blanks
  rw [LocalPrices.reverse_sum A (bill b A L),LocalPrices.reverse_sum A (credit b A L),
    selected_mass,blanks] at tally
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at tally
  rw [charge_flip,fourteen_mass] at tally
  unfold LocalPrices.total at tally ⊢
  unfold fees at tally ⊢
  unfold edgeTotal
  cases b <;> simp [factor,correction] at tally ⊢ <;> omega

end Erdos151.MarkSums.SevenPrices
