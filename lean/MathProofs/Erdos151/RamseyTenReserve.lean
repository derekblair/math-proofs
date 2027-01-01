import MathProofs.Erdos151.RamseyInternalReserve
import MathProofs.Erdos151.RamseyFiveBlankEdges
import MathProofs.Erdos151.RamseyNineCharge

/-! At five blanks the exact ledger retains both copies of the
positive load. At ten doubles the outside estimate also retains
the cost of each missing degree inside the support. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen InternalReserve

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

set_option synthInstance.maxSize 2048 in
theorem five_exact39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (s : (∑ x, (L x).card) = 39) (t : (blank L).card = 5) :
    38 + 2*(blankLoad g.graph L + gains g.graph L) ≤
      weighted g.graph (fun y => extra (L y).card) + mass g.graph (blank L) := by
  have h := of_layer g ok
  have := exact_ledger h
  have := blank_load_sum g.graph L
  have := gain_fee h
  have := sum_nine ok g long s.le
  omega

private theorem reserve_line (n d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 7) :
    32 ≤ 4*d + n*(7-d) + 3*(4-n) + n := by
  interval_cases d <;> omega

theorem reserve_sum (h : Thin A univ 8) {U : Finset Point}
    (low : ∀ y ∈ U, (neighborsIn A univ y).card ≤ 7) :
    6*mass A U + 32*U.card ≤ U.card*(U.card+19) + 4*links A U univ := by
  have each (y) (j : y ∈ U) :
      32 ≤ 4*(neighborsIn A univ y).card + (neighborsIn A U y).card * deficit A y +
        3*shortage A U y + (neighborsIn A U y).card :=
    reserve_line _ _ (min_five h y) (low y j)
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at total
  have cap := InternalReserve.budget h low
  unfold mass at cap
  unfold links mass
  omega

theorem outside_gain (h : Rows A L) {U : Finset Point}
    (out : ∀ x ∉ U, (L x).card ≤ 1) :
    816 + 3*links A U univ ≤ gains A L + 24*U.card + 3*mass A univ := by
  have each (x : Point) (i : x ∈ univ) :
      24 + 3*(if x ∈ U then (neighborsIn A univ x).card else 0) ≤
        gain (L x).card (neighborsIn A univ x).card + (if x ∈ U then 24 else 0) +
          3*(neighborsIn A univ x).card := by
    by_cases j : x ∈ U
    · rw [if_pos j,if_pos j]; omega
    rw [if_neg j,if_neg j]
    have line (a d : ℕ) (one : a ≤ 1) (cap : d ≤ 8) : 24 ≤ gain a d + 3*d := by
      interval_cases a <;> interval_cases d <;> decide
    have := line _ _ (out x j) (h.thin.deg i)
    omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  unfold gains mass links
  omega

theorem ten_profile (L : Point → Label) (s : (∑ x, (L x).card) = 39)
    (t : (blank L).card = 5) (p : (once L).card = 19) :
    let U := supportOf fun x => extra (L x).card
    U.card = 10 ∧ ∀ y ∈ U, (L y).card = 2 := by
  let U := supportOf fun x => extra (L x).card
  have size : U.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
  rw [t,p] at size
  refine ⟨size,?_⟩
  intro y i
  have : 0 < (L y).card - 1 := (mem_filter.mp i).2
  have := label_limit L y
  omega

/-- When all the weight is on ten doubles, the positive mass must
be 38 and the gain at least three. This already rules out 127 edges. -/
theorem ten_reserve (h : Rows A L)
    (upper : mass A univ ≤ 256) (s : (∑ x, (L x).card) = 39)
    (t : (blank L).card = 5) (p : (once L).card = 19)
    (exactCost : 38 + 2*(blankLoad A L + gains A L) ≤
      weighted A (fun y => extra (L y).card) + mass A (blank L)) :
    mass A univ = 256 ∧ mass A (blank L) = 10 ∧ 3 ≤ gains A L ∧ blankLoad A L + gains A L ≤ 5 ∧
      (∑ a, links A (blank L) (row L a)) ≤ 32 ∧
      mass A (supportOf fun y => extra (L y).card) = 38 := by
  let w := fun x => extra (L x).card
  let U := supportOf w
  obtain ⟨ten,two⟩ := ten_profile L s t p
  change U.card = 10 at ten
  have low (y) (i : y ∈ U) : (neighborsIn A univ y).card ≤ 7 := by
    have := h.degree y
    have := two y i
    omega
  have out (y) (j : y ∉ U) : (L y).card ≤ 1 := by
    by_contra! big
    exact j (mem_filter.mpr ⟨mem_univ _,show 0 < (L y).card - 1 by omega⟩)
  have unit (y) (i : y ∈ U) : w y = 1 := by
    change (L y).card - 1 = 1
    rw [two y i]
  have eq : weighted A w = mass A U :=
    (Heavy.restrict_total A w).symm.trans (LowPairs.unit_total (A := A) (D := U) (w := w) unit)
  have reserve := reserve_sum h.thin low
  rw [ten] at reserve
  have outside := outside_gain h out
  rw [ten] at outside
  have high := five_blank_edges h t p.ge
  have hit := blank_deficit h upper
  have balance := blank_load_sum A L
  have cap := sum_le_sum (s := blank L) fun y _ => h.thin.deg (mem_univ y)
  rw [sum_const,smul_eq_mul,t] at cap
  change links A (blank L) univ ≤ 5 * 8 at cap
  change 38 + 2*(blankLoad A L + gains A L) ≤ weighted A w + mass A (blank L) at exactCost
  rw [eq] at exactCost
  have large : 38 ≤ mass A U := by omega
  have upperGain : 9 * mass A U ≤ 2*gains A L + 339 := by omega
  have sharp : mass A U = 38 := by omega
  have inside : 65 ≤ links A U univ := by omega
  rw [row_contacts]
  refine ⟨?_,?_,?_,?_,?_,sharp⟩ <;> omega

end Erdos151.MarkSums
