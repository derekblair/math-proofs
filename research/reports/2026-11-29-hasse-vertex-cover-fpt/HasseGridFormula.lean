import HasseGridVisits
import HasseGridDrains

/-! The number of transitions outside determinant inspections is
independent of the point. Sum the mask costs once and charge one copy
per point. The only remaining term is the sum of inspections. -/
namespace HasseCounting.Stack
namespace Minor
open Odometer
set_option maxHeartbeats 2500000

def checkFixed (k W : ℕ) :=
  Det.detTicks k W + (W+2) + 1 + 1 + (k*k*(W+1)+1) + (k+1)

def rawFixed (M W : ℕ) (qs ps : List ℕ) :=
  if ps = [] then 1 else
    buildTicks W (ps.map (· * M)).reverse qs.reverse + (2*ps.length+2) +
      checkFixed ps.length W + 1

def augFixed (M W : ℕ) (qs ps : List ℕ) (k : ℕ) :=
  let n := ps.length
  1 + (2*k+3) + (3*(W+1)+4 + (n*(3*(W+1)+5) + 1 + (n+1))) +
    buildTicks W (ps.map (· * M)).reverse (k :: qs.reverse) + (2*n+2) + 1 +
    checkFixed (n+1) W + (k+1) + (2*k+3)

def testsFixed (M c W : ℕ) (w : List ℕ) :=
  let ps := picks w 0 c
  let qs := picks w c M
  if ps.length = qs.length then
    rawFixed M W qs ps + scanTicks (augFixed M W qs ps) (skips w c M).reverse
  else 0

def minorsFixed (M c W : ℕ) :=
  minorsCharge M c fun w => roundCharge M c w (testsFixed M c W w)

private theorem scan_split (xs : List ℕ) (f g a b : ℕ → ℕ)
    (eq : ∀ k, f k + a k = g k + b k) :
    scanTicks f xs + (xs.map a).sum = scanTicks g xs + (xs.map b).sum := by
  have pre (i : ℕ) (hi : i ≤ xs.length) :
      (∑ j ∈ Finset.range i, (f (xs.getD j 0)+1)) + ((xs.take i).map a).sum =
      (∑ j ∈ Finset.range i, (g (xs.getD j 0)+1)) + ((xs.take i).map b).sum := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h : i < xs.length := hi
      have prev := ih h.le
      have next := eq xs[i]
      rw [Finset.sum_range_succ,Finset.sum_range_succ,List.getD_eq_getElem _ _ h,
        List.take_add_one,List.getElem?_eq_getElem h,Option.toList_some]
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_singleton]
      omega
  have total := pre xs.length le_rfl
  rw [List.take_of_length_le le_rfl] at total
  unfold scanTicks
  omega

private theorem tests_split (M c W : ℕ) (P : ℕ → ℕ → ℤ) (w : List ℕ) :
    testsTicks M c W P w + roundBad W P c M w = testsFixed M c W w +
      ((roundValues P c M w).map (inspection W)).sum := by
  let ps := picks w 0 c
  let qs := picks w c M
  let fs := skips w c M
  by_cases hl : ps.length = qs.length
  · let see := fun k => inspection W
      (Matrix.of fun i j : Fin (ps.length+1) => augSub P qs ps k i j).det
    have aug := scan_split fs.reverse (augTicks M W P qs ps) (augFixed M W qs ps)
      (augBad W P qs ps) see (by
        intro k
        simp only [augTicks,augFixed,augBad,see,checkFixed,checkTicks,inspection]
        omega)
    simp only [List.map_reverse,List.sum_reverse] at aug
    have raw : rawTicks M W P qs ps + rawBad W P qs ps = rawFixed M W qs ps +
        ((if ps = [] then [] else
          [(Matrix.of fun i j : Fin ps.length => sub P qs ps i j).det]).map (inspection W)).sum := by
      by_cases nil : ps = []
      · simp [nil,rawTicks,rawFixed,rawBad]
      · simp only [rawTicks,rawFixed,rawBad,ite_eq_right nil,List.map_cons,List.map_nil,
          List.sum_singleton,checkFixed,checkTicks,inspection]
        omega
    have ok : (picks w 0 c).length = (picks w c M).length := hl
    simp only [testsTicks,roundBad,testsFixed,roundValues,ite_eq_left ok,List.map_append,
      List.sum_append,List.map_map,augsTicks]
    have combine {x y u v a b d e : ℕ} (h : x+u = a+d) (k : y+v = b+e) :
        x+y+(u+v) = a+b+(d+e) := by omega
    exact combine raw aug
  · have fail : (picks w 0 c).length ≠ (picks w c M).length := hl
    simp [testsTicks,roundBad,testsFixed,roundValues,fail]

theorem minorsTicks_split (M c W : ℕ) (P : ℕ → ℕ → ℤ) :
    minorsTicks M c W P + minorsBad W P c M =
      minorsFixed M c W + visitsSum P c M (inspection W) := by
  let price := fun w => roundCharge M c w (testsFixed M c W w)
  have total : (sweepTicks 2 (c+M) (roundTicks M c W P)) + minorsBad W P c M =
      sweepTicks 2 (c+M) price + visitsSum P c M (inspection W) := by
    unfold sweepTicks minorsBad visitsSum
    have step {x y a b : ℕ} (h : x+a = y+b) : x+1+a = y+1+b := by omega
    refine step ?_
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := tests_split M c W P (unrank 2 (c+M) (2^(c+M)-1-j))
    simp only [price,roundTicks,roundCharge]
    omega
  change minorsCharge M c (roundTicks M c W P) + _ = minorsCharge M c price + _
  unfold minorsCharge
  omega

end Minor

namespace SampleSweep.Segment
open Minor Grid
set_option maxHeartbeats 2500000

def filterFixed (M c W G : ℕ) :=
  let each := gridRoundTicks M c W (minorsFixed M c W) 0 + 1
  (3*(c*M*(W+1))+3) + (G*each + G + 2) + (c*M*(W+1)+1)

private theorem filterFixed_eq (M c W G : ℕ) :
    filterFixed M c W G = filterTicks M c W G (fun _ => (minorsFixed M c W,0)) := by
  simp only [filterFixed,filterTicks,Finset.sum_const,Finset.card_range,smul_eq_mul]

/-- The grid cost before charging the set bits and the failure pushes
and drains. Its per-point term is constant across the entire grid. -/
def gridFixed (h n : ℕ) :=
  let W := Layout.width h n
  let M := 2*h+2
  let c := h*(h+3)
  Layout.sizesTicks h n + (Layout.tablesTicks W h +
    filterFixed M c W (Layout.points h n))

theorem measuredFilter_split (M c W G : ℕ) (D B : ℕ → ℕ → ℤ) :
    measuredFilter M c W G D B =
      filterFixed M c W G +
      ∑ j ∈ Finset.range G, visitsSum (pt D B (j+1)) c M (inspection W) := by
  have point (j : ℕ) :
      gridRoundTicks M c W (minorsTicks M c W (pt D B (j+1)))
          (minorsBad W (pt D B (j+1)) c M) + 1 =
        (gridRoundTicks M c W (minorsFixed M c W) 0 + 1) +
          visitsSum (pt D B (j+1)) c M (inspection W) := by
    have h := minorsTicks_split M c W (pt D B (j+1))
    unfold gridRoundTicks
    omega
  simp only [measuredFilter,filterFixed_eq,filterTicks,minorStats,point,Finset.sum_add_distrib]
  omega

theorem splitGridTicks_eq (h n : ℕ) :
    splitGridTicks h n = gridFixed h n + Layout.gridInspections h n := by
  simp only [splitGridTicks,gridFixed,measuredFilter_split,Layout.gridInspections,
    Layout.gridVisits,Nat.add_assoc]

theorem gridTicks_formula (h n : ℕ) :
    gridTicks h n = gridFixed h n + Layout.gridInspections h n := by
  rw [gridTicks_split,splitGridTicks_eq]

/-- Widening old words requires only the negative count there. The last
term inspects the one new point at its new width. -/
theorem gridTicks_succ (h n : ℕ) :
    gridTicks h (n+1) + gridFixed h n =
      gridTicks h n + gridFixed h (n+1) + types h * Layout.gridVisits h n negative +
        visitsSum (pt (acceptZ h) powerZ (Layout.points h n+1)) (h*(h+3)) (2*h+2)
          (inspection (Layout.width h (n+1))) := by
  rw [gridTicks_formula,gridTicks_formula,Layout.gridInspections_succ]
  omega

end SampleSweep.Segment
end HasseCounting.Stack
