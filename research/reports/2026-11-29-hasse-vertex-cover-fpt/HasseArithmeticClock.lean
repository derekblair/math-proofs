import HasseArithmeticCell
import HasseUnitClock
import HasseGridPairs

/-! An arithmetic duration for every retained point, including repeated
types. The expression uses no trial fuel, machine store or prior results.
The outer schedule still supplies the valid order cuts. -/
namespace HasseCounting.Stack.SampleSweep
open Reg HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

namespace Clock

def arithmeticPrice (h w t : ℕ) : FramePrice := fun _ r m p =>
  arithmeticFinish w h t ((p (active (Alphabet r))).toNat - 1) m (subTarget p)

def arithmeticVisit (M h w t r : ℕ) : UnitTimer M r :=
  pricedVisit (arithmeticPrice h w t) M w r

theorem arithmeticPrices (I : Input) (j : ℕ) (hj : j < Loop.rounds I)
    (hv : Loop.valid I j = true) (ho : Points.order I j ≠ List.nil)
    (t : ℕ) (ht : t ∈ Reader.retained I) (rest : List ℕ) (out : List Bool) :
    Prices I j t rest out (pairedRecords.tables.budget.time I)
      (arithmeticPrice (Exec.core I).length (width I - 1) t) := by
  intro r D m p s reach pos
  exact finish_arithmetic I j hj hv ho t ht rest out reach pos

end Clock

namespace Segment
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def arithmeticRoot (h n t : ℕ) (census : List ℕ) :=
  pricedRoot (Clock.arithmeticPrice h (Reader.pairWidth h n - 1) t) h n census

theorem recursiveTicks_arithmetic (I : Input) (j : ℕ) (hj : j < Loop.rounds I)
    (hv : Loop.valid I j = true) (ho : Points.order I j ≠ List.nil)
    (t : ℕ) (ht : t ∈ Reader.retained I) (rest : List ℕ) (out : List Bool) :
    recursiveTicks I j t rest out =
      arithmeticRoot (Exec.core I).length I.n t (Loop.roundCensus I j) :=
  recursiveTicks_price I j t rest out _ (Clock.arithmeticPrices I j hj hv ho t ht rest out)

/-- The same duration works with arbitrary pending points and completed records. -/
theorem rootFlow_arithmetic (I : Input) (j : ℕ) (hj : j < Loop.rounds I)
    (hv : Loop.valid I j = true) (ho : Points.order I j ≠ List.nil)
    (t : ℕ) (ht : t ∈ Reader.retained I) (rest : List ℕ) (out : List Bool) :
    let s := countedRoot I j t rest out
    Runs rootFlow s (s[total ↦ enc (width I) (numerator I j t)])
      (arithmeticRoot (Exec.core I).length I.n t (Loop.roundCensus I j)) := by
  rw [← recursiveTicks_arithmetic I j hj hv ho t ht rest out]
  exact rootFlow_exact I j hj hv ho t ht rest out

def arithmeticAt (I : Input) (j : ℕ) :=
  let xs := Loop.roundCensus I j
  let h := (Exec.core I).length
  if xs.all (fun x => decide (x ≤ 1)) then
    (nodes I).length * unitRoot h I.n xs
  else ((nodes I).reverse.map fun t => arithmeticRoot h I.n t xs).sum

def arithmeticOrder (I : Input) (d : Cut) := arithmeticAt I d.index

theorem perOrder_arithmetic (I : Input) (d : Cut) (valid : Valid I d)
    (pos : 0 < (Exec.core I).length) : perOrder I d = arithmeticOrder I d := by
  dsimp only [arithmeticOrder, arithmeticAt]
  split
  · rename_i test
    exact perOrder_unit I d valid pos (by simpa using test)
  have ho : Points.order I d.index ≠ [] := by
    intro e
    have len : (Points.order I d.index).length = (Exec.core I).length := Points.pick_length I d.index
    rw [e,List.length_nil] at len
    exact (Nat.ne_of_gt pos) len.symm
  rw [perOrder_recursive I d valid pos,recursiveOrder]
  refine congrArg List.sum (List.map_congr_left fun t mem => ?_)
  have ht := List.mem_reverse.mp mem
  rw [nodes,Reader.tableNodes_eq] at ht
  exact recursiveTicks_arithmetic I d.index valid.1 valid.2 ho t ht List.nil List.nil

def compactShared (h n : ℕ) :=
  gridFixed h n + Layout.gridVisits h n (Minor.compactInspection (Layout.width h n)) +
    rootFixed h n + reconstructionTicks h n

theorem compactShared_eq (h n : ℕ) : compactShared h n = sharedTicks h n := by
  rw [compactShared,sharedTicks,gridTicks_compact]

/-- For a nonempty proper core the only recorded cuts are in the outside
schedule. All terms inside each cut are functions of the sizes, the
ordered census and the integer grid. -/
theorem arithmetic_times (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    let w := (automatic I).result
    (pairedLiteral I).result.last = outside w.last w.cuts +
        (w.cuts.map (arithmeticOrder I)).sum +
        (Exec.candidates I).card * compactShared (Exec.core I).length I.n ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I := by
  dsimp only
  rw [compactShared_eq]
  apply literal_times_common I pos lt (arithmeticOrder I) (sharedTicks (Exec.core I).length I.n)
  intro d valid
  dsimp only
  rw [← perOrder_arithmetic I d valid pos]
  exact independent_clock I pos d valid

end Segment
end HasseCounting.Stack.SampleSweep
