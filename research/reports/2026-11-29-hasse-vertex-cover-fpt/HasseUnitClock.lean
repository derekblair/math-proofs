import HassePriceRecurrence
import HasseGridFormula

/-! On a census with entries at most one, positive frames close their
initial bank. Their times need no matrix, point, store or observation
limit. Count one recursive solve and charge it once per retained point. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep CoMoMContraction
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

namespace Clock
variable {M r : ℕ}

def unitFinish (h w r : ℕ) (m : Fin M → ℕ) :=
  Dot.ticks w h r m + (32*w+66 + finishCellTicks w false false + releaseTicks M r (w+1) 0)

def unitPrice (h w : ℕ) : FramePrice := fun _ r m _ => unitFinish h w r m

def unitPositive (h w : ℕ) (sub : UnitTimer M r) (m : Fin M → ℕ) (q : Alphabet r → ℤ) :=
  pricedPositive w sub m q (unitFinish h w r m)

def unitVisit (M h w : ℕ) (r : ℕ) : UnitTimer M r :=
  pricedVisit (unitPrice h w) M w r

private theorem unitPrices (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool)
    (small : ∀ a ∈ Loop.roundCensus I j, a ≤ 1) (limit : ℕ) :
    Prices I j t rest out limit (unitPrice (Exec.core I).length (width I - 1)) := by
  intro r D m p s reach pos
  have one := unitTarget I j t rest out small reach pos
  have size := (sampleData_of_reach I j t rest out reach).coreSize
  have lev : (p (active (Alphabet r))).toNat - 1 = 0 := by omega
  unfold finishTicks pairedFinishTicks unitPrice unitFinish
  rw [lev,size,length_unary,FinishClock.ticks_zero]

/-- The equality holds throughout the recursion, even before a
sufficient limit has been chosen for general positive frames. -/
theorem visit_unit (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool)
    (small : ∀ a ∈ Loop.roundCensus I j, a ≤ 1) (limit d : ℕ) :
    ∀ D m p s, BankReach (BankSeed I j t rest out) (width I - 1) d D m p s → ∀ root,
      visit _ (width I - 1) limit d D m p s root =
        unitVisit _ (Exec.core I).length (width I - 1) d m p root := by
  exact visit_price I j t rest out limit _ (unitPrices I j t rest out small limit) d

end Clock

namespace Segment

/-- The census is in the original column order. -/
def unitRoot (h n : ℕ) (census : List ℕ) :=
  pricedRoot (Clock.unitPrice h (Reader.pairWidth h n - 1)) h n census

theorem recursiveTicks_unit (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool)
    (small : ∀ a ∈ Loop.roundCensus I j, a ≤ 1) :
    recursiveTicks I j t rest out = unitRoot (Exec.core I).length I.n (Loop.roundCensus I j) := by
  exact recursiveTicks_price I j t rest out _ (Clock.unitPrices I j t rest out small _)

theorem oneRoot_unit (I : Input) (d : Cut) (t : ℕ) (ok : AtRoot I d t)
    (small : ∀ a ∈ Loop.roundCensus I d.index, a ≤ 1) :
    (oneRoot I d t ok).1 = unitRoot (Exec.core I).length I.n (Loop.roundCensus I d.index) := by
  rw [oneRoot_recursive I d t ok [] [], recursiveTicks_unit I d.index t [] [] small]

theorem perOrder_unit (I : Input) (d : Cut) (valid : Valid I d)
    (pos : 0 < (Exec.core I).length) (small : ∀ a ∈ Loop.roundCensus I d.index, a ≤ 1) :
    perOrder I d =
      (nodes I).length * unitRoot (Exec.core I).length I.n (Loop.roundCensus I d.index) := by
  have same : (fun t => recursiveTicks I d.index t [] []) =
      fun _ : ℕ => unitRoot (Exec.core I).length I.n (Loop.roundCensus I d.index) :=
    funext fun t => recursiveTicks_unit I d.index t [] [] small
  rw [perOrder_recursive I d valid pos,recursiveOrder,same,List.map_const',
    List.sum_replicate,List.length_reverse,smul_eq_mul]

/-- Repeated types in one order need trials only for that order. -/
def mixedOrder (I : Input) (d : Cut) :=
  let xs := Loop.roundCensus I d.index
  if xs.all (fun x => decide (x ≤ 1)) then
    (nodes I).length * unitRoot (Exec.core I).length I.n xs
  else timedOrder I d

def sharedFormula (h n : ℕ) :=
  gridFixed h n + Layout.gridInspections h n + rootFixed h n + reconstructionTicks h n

theorem sharedFormula_eq (h n : ℕ) : sharedFormula h n = sharedTicks h n := by
  rw [sharedFormula,sharedTicks,gridTicks_formula]

theorem mixed_times (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    let w := (automatic I).result
    (pairedLiteral I).result.last = outside w.last w.cuts +
        (w.cuts.map (mixedOrder I)).sum +
        (Exec.candidates I).card * sharedFormula (Exec.core I).length I.n ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I := by
  dsimp only
  rw [sharedFormula_eq]
  apply literal_times_common I pos lt (mixedOrder I) (sharedTicks (Exec.core I).length I.n)
  intro d valid
  have same : mixedOrder I d = perOrder I d := by
    dsimp only [mixedOrder]
    split
    · rename_i test
      have small : ∀ x ∈ Loop.roundCensus I d.index, x ≤ 1 := by simpa using test
      exact (perOrder_unit I d valid pos small).symm
    · exact timedOrder_eq I d
  dsimp only
  rw [same]
  exact independent_clock I pos d valid

end Segment
end HasseCounting.Stack.SampleSweep
