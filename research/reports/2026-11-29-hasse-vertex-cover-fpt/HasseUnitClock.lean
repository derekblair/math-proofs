import HasseRecursiveTrial
import HasseGridFormula

/-! On a census with entries at most one, positive frames close their
initial bank. Their times need no matrix, point, store or observation
limit. Count one recursive solve and charge it once per retained point. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep CoMoMContraction
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

namespace Clock
variable {M r w : ℕ}

abbrev UnitTimer (M r : ℕ) := (Fin M → ℕ) → (Alphabet r → ℤ) → Bool → ℕ

def unitFinish (h w r : ℕ) (m : Fin M → ℕ) :=
  Dot.ticks w h r m + (32*w+66 + finishCellTicks w false false + releaseTicks M r (w+1) 0)

def unitPositive (h w : ℕ) (sub : UnitTimer M r) (m : Fin M → ℕ) (q : Alphabet r → ℤ) :=
  let cells := fun (j : ℕ) (k : Fin M) =>
    childTicks w (sub (VertexCoverMoments.bump m k) (shiftedP M q j))
  childTicks w (sub m q) + (fillTicks M r (blockTicks w r m cells) + unitFinish h w r m)

/-- Negative shifted targets still terminate early. Every accepted
offset at a positive frame still issues all its slot calls. -/
def unitVisit (M h w : ℕ) : (r : ℕ) → UnitTimer M r
  | 0 => fun _ _ root => guards root + 1 + (3*w+7)
  | r+1 => fun m p root =>
    let x := p (active (Alphabet r))
    let sub := unitVisit M h w r
    coordinate root w x +
      (if x < 0 then 3*(w+1)+2
       else if x = 0 then sub m (subTarget p) root
       else 2 + unitPositive h w sub m (subTarget p) + (if root then 1 else 0))

open Odometer in
private theorem fill_eq {m : Fin M → ℕ} {f g : ℕ → Fin M → ℕ}
    (h : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M → ∀ k, f j k = g j k) :
    fillTicks M r (blockTicks w r m f) = fillTicks M r (blockTicks w r m g) := by
  have eq : fillPrefix M r (blockTicks w r m f) ((M+1)^r) =
      fillPrefix M r (blockTicks w r m g) ((M+1)^r) := by
    unfold fillPrefix
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases ok : (tuple M r j).sum ≤ M
    · have same : f j = g j := funext (h j (Finset.mem_range.mp hj) (by rwa [roundDegree]))
      simp only [if_pos ok,blockTicks,same]
    · simp only [if_neg ok]
  unfold fillTicks
  rw [eq]

/-- The equality holds throughout the recursion, even before a
sufficient limit has been chosen for general positive frames. -/
theorem visit_unit (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool)
    (small : ∀ a ∈ Loop.roundCensus I j, a ≤ 1) (limit d : ℕ) :
    ∀ D m p s, BankReach (BankSeed I j t rest out) (width I - 1) d D m p s → ∀ root,
      visit _ (width I - 1) limit d D m p s root =
        unitVisit _ (Exec.core I).length (width I - 1) d m p root := by
  induction d with
  | zero =>
    intro D m p s _ root
    simp only [visit,unitVisit]
  | succ r ih =>
    intro D m p s reach root
    simp only [visit,unitVisit]
    refine congrArg₂ Nat.add rfl ?_
    by_cases neg : p (active (Alphabet r)) < 0
    · simp only [if_pos neg]
    simp only [if_neg neg]
    by_cases zero : p (active (Alphabet r)) = 0
    · simp only [if_pos zero]
      exact ih _ _ _ _ (reach.zero zero) root
    have pos : 0 < p (active (Alphabet r)) := by omega
    simp only [if_neg zero,positiveTicks,unitPositive]
    refine congrArg₂ Nat.add (congrArg₂ Nat.add rfl
      (congrArg₂ Nat.add ?_ (congrArg₂ Nat.add (fill_eq ?_) ?_))) rfl
    · unfold childTicks
      rw [ih _ _ _ _ (reach.scalar pos) false]
    · intro a ha ok k
      simp only [cellTicks,childTicks]
      rw [ih _ _ _ _ (reach.cell pos a ha ok k) false]
    · have one := unitTarget I j t rest out small reach pos
      have size := (sampleData_of_reach I j t rest out reach).coreSize
      have lev : (p (active (Alphabet r))).toNat - 1 = 0 := by omega
      unfold finishTicks pairedFinishTicks unitFinish
      rw [lev,size,length_unary,FinishClock.ticks_zero]

end Clock

namespace Segment

private def rootAt (k h W : ℕ) (census : List ℕ) :=
  let r := types k
  let p := fun i : Alphabet r =>
    (census.map (fun x : ℕ => (x : ℤ))).getD (Exec.number r i).val 0
  16*W+14+(1+Clock.unitVisit (2*k+2) h (W-1) r (fun _ => 1) p true+2)

/-- The census is in the original column order. -/
def unitRoot (h n : ℕ) (census : List ℕ) :=
  rootAt h h (Reader.pairWidth h n) census

theorem recursiveTicks_unit (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool)
    (small : ∀ a ∈ Loop.roundCensus I j, a ≤ 1) :
    recursiveTicks I j t rest out = unitRoot (Exec.core I).length I.n (Loop.roundCensus I j) := by
  let r := types (Points.order I j).length
  have pop : (fun i : Alphabet r =>
      ((Loop.roundCensus I j).map (fun x : ℕ => (x : ℤ))).getD (Exec.number r i).val 0) =
      Points.roundP I j := by
    have xs := congrArg List.reverse (census_rows I j)
    rw [List.reverse_reverse] at xs
    funext i
    rw [xs,List.getD_eq_getElem _ _ (by
      rw [List.length_reverse,Child.rows_length]
      exact (Exec.number r i).isLt)]
    exact rows_number _ _ i
  dsimp only [recursiveTicks]
  rw [Clock.visit_unit I j t rest out small _ _ _ _ _ _ (.root .start) true,← pop]
  change rootAt (Points.order I j).length (Exec.core I).length (width I) (Loop.roundCensus I j) = _
  rw [show (Points.order I j).length = (Exec.core I).length from Points.pick_length I j] <;> rfl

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
  rw [same]
  exact independent_clock I pos d valid

end Segment
end HasseCounting.Stack.SampleSweep
