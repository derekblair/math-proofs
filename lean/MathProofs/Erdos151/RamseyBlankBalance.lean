import MathProofs.Erdos151.RamseyFiveLoad

/-! Keep the contacts at both ends of an edge. Blank-blank edges
then have to be subtracted once. This improves the allowance for
eight blanks, even without fixing the number of residual edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

theorem balanced_cost : ∀ i ≤ 6, ∀ j ≤ 6, i+j ≤ 6 →
    copies (i+j) + charge i + charge j + zeroWt i * j + zeroWt j * i + zeroWt i * zeroWt j =
      14 + extra i * extra j + zeroWt i + zeroWt j := by
  decide +kernel

private theorem reverse_cost (A : SimpleGraph Point) (f : Point → Point → ℕ) :
    (∑ x, ∑ y ∈ neighborsIn A univ x, f y x) =
      ∑ x, ∑ y ∈ neighborsIn A univ x, f x y := by
  simp only [neighborsIn,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [A.adj_comm y x]

private theorem contact_sum (A : SimpleGraph Point) (L : Point → Label) :
    (∑ x, ∑ y ∈ neighborsIn A univ x, zeroWt (L x).card * (L y).card) =
      ∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, (L y).card := by
  conv_rhs => rw [blank,sum_filter]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  simp only [zeroWt,ite_mul,one_mul,zero_mul]

set_option maxHeartbeats 800000 in
/-- The weighted sum and the blank mass count both directions. -/
theorem exact_ledger (h : Rows A L) :
    edgeTotal A L + 2 * fees A L + mass A (blank L) +
        2 * (∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, (L y).card) =
      14 * mass A univ + weighted A (fun x => extra (L x).card) +
        2 * links A (blank L) univ := by
  have each (x : Point) (_ : x ∈ (univ : Finset Point)) (y) (u : y ∈ neighborsIn A univ x) :
      copies (L x ∪ L y).card + charge (L x).card + charge (L y).card +
        zeroWt (L x).card * (L y).card + zeroWt (L y).card * (L x).card +
        zeroWt (L x).card * zeroWt (L y).card =
      14 + extra (L x).card * extra (L y).card + zeroWt (L x).card + zeroWt (L y).card := by
    have sz : (L x ∪ L y).card ≤ 6 := by simpa using card_le_univ (L x ∪ L y)
    rw [card_union_of_disjoint (h.apart x y (mem_neighbors.mp u).2)] at sz ⊢
    exact balanced_cost _ (by omega) _ (by omega) sz
  have eq := sum_congr rfl fun x m => sum_congr rfl (each x m)
  simp only [sum_add_distrib] at eq
  rw [reverse_cost A (fun x y => zeroWt (L x).card * (L y).card),
    reverse_cost A (fun x _ => zeroWt (L x).card),contact_sum] at eq
  simp only [sum_const,smul_eq_mul] at eq
  rw [charge_flip,fourteen_mass] at eq
  have deg : (∑ x, (neighborsIn A univ x).card * zeroWt (L x).card) =
      links A (blank L) univ := by
    simp only [links,blank,sum_filter,zeroWt,mul_ite,mul_one,mul_zero]
  rw [deg] at eq
  have blanks := blank_mass A L
  unfold weighted at blanks
  unfold fees at eq ⊢
  unfold edgeTotal weighted
  omega

theorem balanced_ledger (h : Rows A L) (c : CoversBlanks A L) :
    edgeTotal A L + 2 * fees A L + mass A (blank L) ≤
      14 * mass A univ + weighted A (fun x => extra (L x).card) + 4 * (blank L).card := by
  have contacts := sum_le_sum (s := blank L) fun _ m => six_contacts c m
  rw [sum_const,smul_eq_mul] at contacts
  have deg := sum_le_sum (s := blank L) fun x _ => h.thin.deg (mem_univ x)
  rw [sum_const,smul_eq_mul] at deg
  change links A (blank L) univ ≤ _ at deg
  have := exact_ledger h
  omega

theorem eight_charge (h : Rows A L) (c : CoversBlanks A L) (t : (blank L).card = 8) :
    edgeTotal A L + 2 * fees A L ≤
      14 * mass A univ + weighted A (fun x => extra (L x).card) + 12 := by
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [t] at low
  change 20 ≤ mass A (blank L) at low
  have := balanced_ledger h c
  omega

end Erdos151.MarkSums
