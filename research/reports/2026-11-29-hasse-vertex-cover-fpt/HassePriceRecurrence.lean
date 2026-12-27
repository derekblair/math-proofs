import HasseRecursiveTrial

/-! A common recursion for clocks that price a positive frame from
its slot multiplicities and signed population. The closure law is
only needed on reachable frames. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep CoMoMContraction
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

namespace Clock
variable {M r w : ℕ}

abbrev UnitTimer (M r : ℕ) := (Fin M → ℕ) → (Alphabet r → ℤ) → Bool → ℕ

abbrev FramePrice := (M r : ℕ) → (Fin M → ℕ) → (Alphabet (r+1) → ℤ) → ℕ

def pricedPositive (w : ℕ) (sub : UnitTimer M r) (m : Fin M → ℕ)
    (q : Alphabet r → ℤ) (finish : ℕ) :=
  let cells := fun (j : ℕ) (k : Fin M) =>
    childTicks w (sub (VertexCoverMoments.bump m k) (shiftedP M q j))
  childTicks w (sub m q) + (fillTicks M r (blockTicks w r m cells) + finish)

/-- Negative shifted targets still terminate early. Every accepted
offset at a positive frame still issues all its slot calls. -/
def pricedVisit (price : FramePrice) (M w : ℕ) : (r : ℕ) → UnitTimer M r
  | 0 => fun _ _ root => guards root + 1 + (3*w+7)
  | r+1 => fun m p root =>
    let x := p (active (Alphabet r))
    let sub := pricedVisit price M w r
    coordinate root w x +
      (if x < 0 then 3*(w+1)+2
       else if x = 0 then sub m (subTarget p) root
       else 2 + pricedPositive w sub m (subTarget p) (price M r m p) + (if root then 1 else 0))

open Odometer in
theorem fill_eq {m : Fin M → ℕ} {f g : ℕ → Fin M → ℕ}
    (h : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M → ∀ k, f j k = g j k) :
    fillTicks M r (blockTicks w r m f) = fillTicks M r (blockTicks w r m g) := by
  have eq : fillPrefix M r (blockTicks w r m f) ((M+1)^r) =
      fillPrefix M r (blockTicks w r m g) ((M+1)^r) := by
    unfold fillPrefix
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases ok : (tuple M r j).sum ≤ M
    · have same : f j = g j := funext (h j (Finset.mem_range.mp hj) (by rwa [roundDegree]))
      simp only [ite_eq_left ok,blockTicks,same]
    · simp only [ite_eq_right ok]
  unfold fillTicks
  rw [eq]

def Prices (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool)
    (limit : ℕ) (price : FramePrice) : Prop :=
  ∀ r D m p s, BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m p s →
    0 < p (active (Alphabet r)) →
      finishTicks (width I - 1) limit D m p s = price _ r m p

theorem visit_price (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool)
    (limit : ℕ) (price : FramePrice) (close : Prices I j t rest out limit price) (d : ℕ) :
    ∀ D m p s, BankReach (BankSeed I j t rest out) (width I - 1) d D m p s → ∀ root,
      visit _ (width I - 1) limit d D m p s root =
        pricedVisit price _ (width I - 1) d m p root := by
  induction d with
  | zero =>
    intro D m p s _ root
    simp only [visit,pricedVisit]
  | succ r ih =>
    intro D m p s reach root
    simp only [visit,pricedVisit]
    refine congrArg₂ Nat.add rfl ?_
    by_cases neg : p (active (Alphabet r)) < 0
    · simp only [ite_eq_left neg]
    simp only [ite_eq_right neg]
    by_cases zero : p (active (Alphabet r)) = 0
    · simp only [ite_eq_left zero]
      exact ih _ _ _ _ (reach.zero zero) root
    have pos : 0 < p (active (Alphabet r)) := by omega
    simp only [ite_eq_right zero,positiveTicks,pricedPositive]
    refine congrArg₂ Nat.add (congrArg₂ Nat.add rfl
      (congrArg₂ Nat.add ?_ (congrArg₂ Nat.add (fill_eq ?_) ?_))) rfl
    · unfold childTicks
      rw [ih _ _ _ _ (reach.scalar pos) false]
    · intro a ha ok k
      simp only [cellTicks,childTicks]
      rw [ih _ _ _ _ (reach.cell pos a ha ok k) false]
    · exact close _ _ _ _ _ reach pos

end Clock

namespace Segment

private def rootAt (price : Clock.FramePrice) (k W : ℕ) (census : List ℕ) :=
  let r := types k
  let p := fun i : Alphabet r =>
    (census.map (fun x : ℕ => (x : ℤ))).getD (Exec.number r i).val 0
  16*W+14+(1+Clock.pricedVisit price (2*k+2) (W-1) r (fun _ => 1) p true+2)

def pricedRoot (price : Clock.FramePrice) (h n : ℕ) (census : List ℕ) :=
  rootAt price h (Reader.pairWidth h n) census

theorem recursiveTicks_price (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool)
    (price : Clock.FramePrice)
    (close : Clock.Prices I j t rest out (pairedRecords.tables.budget.time I) price) :
    recursiveTicks I j t rest out =
      pricedRoot price (Exec.core I).length I.n (Loop.roundCensus I j) := by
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
  rw [Clock.visit_price I j t rest out _ price close _ _ _ _ _ (.root .start) true,← pop]
  change rootAt price (Points.order I j).length (width I) (Loop.roundCensus I j) = _
  rw [show (Points.order I j).length = (Exec.core I).length from Points.pick_length I j] <;> rfl

end Segment
end HasseCounting.Stack.SampleSweep
