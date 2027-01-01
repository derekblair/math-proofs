import HasseGridFormula
import HasseDetFormula

/-! The record scans are affine in the addresses. Once the number
of columns is known, their only contribution to the cost of testing
a square mask comes from the sum of their bases. -/
namespace HasseCounting.Stack.Minor.Fixed
open Odometer
set_option maxHeartbeats 1800000

private theorem scan (xs : List ℕ) (f : ℕ → ℕ) (a b : ℕ)
    (eq : ∀ x, f x = a*x+b) :
    scanTicks f xs = (a+2)*xs.sum + (b+5)*xs.length + 2 := by
  have restore : (xs.reverse.map fun x => 2*x+4).sum = 2*xs.sum + 4*xs.length := by
    rw [List.map_reverse, List.sum_reverse]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons]
      ring
  have reads : (∑ i ∈ Finset.range xs.length, xs.getD i 0) = xs.sum := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => xs.getD i 0), ← List.sum_ofFn]
    exact congrArg (fun ys : List ℕ => ys.sum) (ofFn_vector (w := xs) rfl)
  rw [scanTicks, restore]
  simp only [eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.mul_sum, reads]
  ring

private def rate (W m : ℕ) := (3*W+8)*m + 4

private def base (W n m q : ℕ) := ((3*W+12)*q + (4*W+23)*m + 10)*n + 2

private theorem build (W : ℕ) (cb rs : List ℕ) :
    buildTicks W cb rs =
      rate W rs.length * cb.sum + base W cb.length rs.length rs.sum := by
  have col (x : ℕ) : columnTicks W rs x =
      ((3*W+8)*rs.length+2)*x + ((3*W+12)*rs.sum+(4*W+23)*rs.length+5) := by
    have entry (q : ℕ) : entryTicks W x q = (3*W+10)*q + ((3*W+8)*x + 4*W+18) := by
      unfold entryTicks Records.readCost
      ring
    rw [columnTicks, scan rs (entryTicks W x) _ _ entry]
    ring
  rw [buildTicks, scan cb (columnTicks W rs) _ _ col]
  unfold rate base
  ring

private def check (W d : ℕ) :=
  Det.detFormula d W + (W+2) + 1 + 1 + (d*d*(W+1)+1) + (d+1)

private theorem check_eq {d : ℕ} (hd : 0 < d) (W : ℕ) : checkFixed d W = check W d := by
  rw [checkFixed, check, Det.det_formula hd]

def bases (ps : List ℕ) := (ps.map (· * 6)).sum

private def raw (W d q : ℕ) := if d = 0 then 1 else
  base W d d q + (2*d+2) + check W d + 1

private theorem raw_eq (W : ℕ) (qs ps : List ℕ) (h : ps.length = qs.length) :
    rawFixed 6 W qs ps = rate W ps.length * bases ps + raw W ps.length qs.sum := by
  by_cases nil : ps = []
  · simp [nil, rawFixed, bases, raw]
  have pos : 0 < ps.length := Nat.pos_of_ne_zero (fun e => nil (List.length_eq_zero_iff.mp e))
  rw [rawFixed, ite_eq_right nil, build, check_eq pos, raw, ite_eq_right pos.ne']
  simp only [List.sum_reverse, List.length_reverse, List.length_map, ← h, bases]
  ring

private def extra (W d q : ℕ) :=
  1 + 3 + (3*(W+1)+4 + (d*(3*(W+1)+5) + 1 + (d+1))) +
    base W d (d+1) q + (2*d+2) + 1 + check W (d+1) + 1 + 3

private theorem extra_eq (W : ℕ) (qs ps : List ℕ) (h : ps.length = qs.length) (k : ℕ) :
    augFixed 6 W qs ps k = ((3*W+12)*ps.length+5)*k +
      (rate W (ps.length+1) * bases ps + extra W ps.length qs.sum) := by
  have hc := check_eq (show 0 < ps.length+1 by omega) W
  simp only [augFixed, build, hc, List.length_cons, List.length_reverse, List.length_map,
    List.sum_cons, List.sum_reverse, ← h, bases, extra, base]
  ring

/-- The charge per unit of column address. Each free row causes
one more scan, this time with an extra row. -/
def slope (W d m : ℕ) := rate W d + rate W (d+1)*m

/-- The remaining charge at a square mask with row sum q and m free
rows having sum f. It includes the reverse transfer of the free list. -/
def intercept (W d q m f : ℕ) :=
  raw W d q + (((3*W+12)*d+7)*f + (extra W d q+5)*m + 2)

theorem tests_eq (W : ℕ) (qs ps fs : List ℕ) (h : ps.length = qs.length) :
    rawFixed 6 W qs ps + scanTicks (augFixed 6 W qs ps) fs.reverse =
      intercept W ps.length qs.sum fs.length fs.sum + slope W ps.length fs.length * bases ps := by
  rw [raw_eq W qs ps h, scan fs.reverse _ _ _ (extra_eq W qs ps h),
    List.length_reverse, List.sum_reverse, intercept, slope]
  ring

end HasseCounting.Stack.Minor.Fixed
