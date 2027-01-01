import HasseEdgeFixedBuild
import HasseEdgeFixedMasks

/-! A column mask pays a fixed charge of its own. The sum over rows
has an intercept and a slope indexed by the number of selected columns.
Thus the 65,536 mask prices need only two column totals at each size. -/
namespace HasseCounting.Stack.Minor.Fixed
open Odometer
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def columnFee (u : List ℕ) :=
  let ps := picks u 0 10
  ((∑ i ∈ Finset.range 10, (colTicks 6 i (u.getD i 0) + 1)) + 1 + 11) +
    61 + (u.map fun d => 2*d+4).sum + (bases ps + ps.length + 1) + (ps.length+1)

def rowFee (W n : ℕ) (v : List ℕ) :=
  let qs := picks v 0 6
  let fs := skips v 0 6
  ((∑ i ∈ Finset.range 6, (rowTicks i (v.getD i 0) + 1)) + 1 + 7) +
    7 + ((v.map fun d => 2*d+4).sum + 1) + (3*min n qs.length+3) + 1 +
    (qs.sum+qs.length+1) + (fs.sum+fs.length+1) + (qs.length+1) +
    (if n = qs.length then intercept W n qs.sum fs.length fs.sum else 0)

def rowRate (W n : ℕ) (v : List ℕ) :=
  if n = (picks v 0 6).length then slope W n (skips v 0 6).length else 0

private theorem payload (W : ℕ) {u : List ℕ} (hu : u.length = 10) (v : List ℕ) :
    roundCharge 6 10 (u ++ v) (testsFixed 6 10 W (u ++ v)) =
      columnFee u + rowFee W (picks u 0 10).length v +
        rowRate W (picks u 0 10).length v * bases (picks u 0 10) := by
  have cols :
      (∑ i ∈ Finset.range 10, (colTicks 6 i ((u ++ v).getD i 0) + 1)) =
      ∑ i ∈ Finset.range 10, (colTicks 6 i (u.getD i 0) + 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h : i < u.length := by rw [hu]; exact Finset.mem_range.mp hi
    rw [List.getD_append _ _ _ _ h]
  simp only [roundCharge, testsFixed, splitTicks, col_mask hu, row_mask hu, free_mask hu,
    cols, row_digit hu, length_ulist, List.length_reverse, List.length_map,
    List.map_reverse, List.sum_reverse, List.map_append, List.sum_append,
    columnFee, rowFee, rowRate]
  by_cases h : (picks u 0 10).length = (picks v 0 6).length
  · simp only [ite_eq_left h]
    rw [tests_eq W _ _ _ h]
    unfold bases
    ring
  · simp only [ite_eq_right h, bases]
    ring

private def size (p : ℕ) := (picks (unrank 2 10 p) 0 10).length
private def address (p : ℕ) := bases (picks (unrank 2 10 p) 0 10)

def columns := ∑ p ∈ Finset.range 1024, columnFee (unrank 2 10 p)

def multiplicity (d : ℕ) := ∑ p ∈ Finset.range 1024, if d = size p then 1 else 0
def addresses (d : ℕ) := ∑ p ∈ Finset.range 1024, if d = size p then address p else 0

private theorem grouped (f g : ℕ → ℕ) :
    (∑ p ∈ Finset.range 1024, (f (size p) + g (size p)*address p)) =
      ∑ d ∈ Finset.range 11, (multiplicity d * f d + g d * addresses d) := by
  conv_rhs =>
    simp only [multiplicity, addresses, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (size p)]
  · simp
  · intro d _ hd
    simp [hd]
  · intro missing
    have lt : size p < 11 := Nat.lt_succ_of_le (length_picks_le _ _ _)
    exact (missing (Finset.mem_range.mpr lt)).elim

def fees (W d : ℕ) := ∑ q ∈ Finset.range 64, rowFee W d (unrank 2 6 q)
def rates (W d : ℕ) := ∑ q ∈ Finset.range 64, rowRate W d (unrank 2 6 q)

theorem grouped_price (W : ℕ) :
    minorsFixed 6 10 W = 786646 + (64*columns +
      ∑ d ∈ Finset.range 11, (multiplicity d * fees W d + rates W d * addresses d)) := by
  have one (p : ℕ) :
      (∑ q ∈ Finset.range 64,
        roundCharge 6 10 (unrank 2 10 p ++ unrank 2 6 q)
          (testsFixed 6 10 W (unrank 2 10 p ++ unrank 2 6 q))) =
        64*columnFee (unrank 2 10 p) + (fees W (size p) + rates W (size p)*address p) := by
    simp only [payload W (length_unrank 2 10 p), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul, ← Finset.sum_mul, size, address, fees, rates, Nat.add_assoc]
  rw [minorsFixed, sweep_price]
  simp only [one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, grouped (fees W) (rates W)]
  rfl

end HasseCounting.Stack.Minor.Fixed
