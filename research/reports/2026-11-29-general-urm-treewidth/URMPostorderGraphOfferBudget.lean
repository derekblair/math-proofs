import URMPostorderGraphBatchCosts
import URMPostorderGraphRipple
import URMPostorderGraphMeasure

/-!
One pair of summands per offered row, including rows that will lose.
At joins remove the addition of zero. At the leaf supply two zeros.
This schedule is for the list recurrence, not for vacant grid positions.
The three subroutine charges below assume their input stacks are ready.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.OfferBudget
open Profiles
open Script (Code Unary)
open BatchProbe (offers RowOf)
variable {t p w : Nat}

abbrev Operands := Int × Int
def sum (a : Operands) := a.1+a.2

def one (u : Unary t) (x : RowOf t) : List Operands :=
  (unary u x.1).map fun y => (x.2,y.2)

def both (x y : RowOf t) : List Operands :=
  (join x.1 y.1).map fun _ => (x.2,y.2)

def additions : Code p w t → List Operands
  | .leaf => [(0,0)]
  | .add _ i d => additions d ++ (BatchProbe.rows d).flatMap (one (.add i))
  | .drop _ i d => additions d ++ (BatchProbe.rows d).flatMap (one (.drop i))
  | .edge e i j d =>
    additions d ++ (BatchProbe.rows d).flatMap (one (.edge i j e.2.1 e.2.2.1 e.2.2.2.toInt))
  | .join l r => additions l ++ additions r ++
    (BatchProbe.rows l).flatMap fun x => (BatchProbe.rows r).flatMap (both x)

theorem aligned (d : Code p w t) :
    (additions d).map sum = (offers d).map Prod.snd := by
  have a (u : Unary t) (x : RowOf t) :
      (one u x).map sum = (Typed.single (alg t) u x).map Prod.snd := by
    simp only [one,Typed.single,Typed.scale,List.map_map,Function.comp_def,alg,sum]
  have b (x y : RowOf t) :
      (both x y).map sum = (Typed.pair (alg t) x y).map Prod.snd := by
    simp only [both,Typed.pair,Typed.scale,alg,join]
    split <;> simp [sum]
  induction d with
  | leaf => rfl
  | _ => simp only [additions,offers,List.map_append,List.map_flatMap, *]

theorem scores (d : Code p w t) (R : Nat) :
    (additions d).length = (Work.run (alg t) d).cost.offers ∧
    ∀ a ∈ additions d, Span Ripple.step Ripple.cells (Ripple.space R)
      (.add false (word (BitVec.ofInt R a.1)) (word (BitVec.ofInt R a.2)) [])
      (Ripple.time R) (.done (word (BitVec.ofInt R (sum a)))) := by
  have len := congrArg List.length (aligned d)
  rw [List.length_map,List.length_map,BatchProbe.count] at len
  exact ⟨len,fun _ _ => Ripple.signed _ _ _⟩

def charge (d : Code p w t) (R : Nat) :=
  ((BatchProbe.batches d).map BatchProbe.fee).sum + (additions d).length * Ripple.time R +
    (Work.run (alg t) d).cost.hits * Measure.time R

theorem total {es : List (Row p w)} (ok : Simple.Promise es) (R : Nat) :
    let t := width es
    let S := 2^(Compact.size t)
    let D := (tree es).nodes
    charge (tree es) R ≤ D*(S*S)*2*(BatchProbe.per t + Ripple.time R + Measure.time R) := by
  intro t S D
  let c := (Work.run (alg t) (tree es)).cost
  have h := (Compact.costs ok).2.2.1
  have offersBound : c.offers ≤ D*(S*S)*2 :=
    Nat.le_trans h.offers (Nat.mul_le_mul_right _ h.requests)
  have hitsBound : c.hits ≤ D*(S*S)*2 :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h.accounted)) offersBound
  rw [charge,(scores _ R).1,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (BatchProbe.total ok)
    (Nat.mul_le_mul_right _ offersBound)) (Nat.mul_le_mul_right _ hitsBound)

end URMBitRun.Graph.OfferBudget

#print axioms URMBitRun.Graph.OfferBudget.aligned
#print axioms URMBitRun.Graph.OfferBudget.scores
#print axioms URMBitRun.Graph.OfferBudget.total
