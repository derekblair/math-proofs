import HasseOrderLoop
import HasseWordFlow

/-! The term of one core order on stacks, starting with its factorial factor.
The product of the factorials of a core order's census is the factorial factor
of the evaluator's term `Exec.fixed` for that order. So the factorial flow, run
on the census stack, multiplies a word by that factor. -/
namespace HasseCounting.Stack.Term
open HasseVertexCoverFPT Arith Odometer Routines

/-- The product of the factorials of the census of an order is the factorial
factor of the evaluator's term for that order. -/
theorem factProd_census {I : Input} (c : List (Vertex I)) :
    factProd (Census.census c (types c.length) (Census.vertices I)) =
      ∏ t, ((Exec.tally c t).factorial : ℤ) := by
  have hlen := Census.length_census c (types c.length) (Census.vertices I)
  rw [factProd,← List.ofFn_getElem_eq_map,List.prod_ofFn]
  refine Fintype.prod_equiv ((finCongr hlen).trans (Exec.number _).symm) _ _ fun i => ?_
  rw [Census.census_tally c i (lt_of_lt_of_eq i.isLt hlen)]
  rfl

/-- The same for the census of round `j` of the order stage. -/
theorem factProd_round (I : Input) (j : ℕ) :
    factProd (Loop.roundCensus I j) =
      ∏ t, ((Exec.tally (pick (Exec.core I) (Loop.tuple I j)) t).factorial : ℤ) := by
  have hl : (pick (Exec.core I) (Loop.tuple I j)).length = (Exec.core I).length := by
    rw [length_pick _ (Loop.tuple_lt I j),Loop.length_tuple]
  rw [Loop.roundCensus,← hl]
  exact factProd_census _

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- On the census of round `j` on `A`, the factorial flow multiplies the word on
`P` by the factorial factor of that order's term, within a number of transitions
linear in the input size and the number of types. -/
theorem factorials_round (u : Wiring K) {A X W W' N N' One C P T T' : K}
    (h : (factStacks u A X W W' N N' One C P T T').Nodup) (w : ℕ) (I : Input) (j : ℕ) (p : ℤ)
    {s : Store K} (hA : s A = ulist (Loop.roundCensus I j)) (hX : s X = [])
    (hW : s W = unary (w+1)) (hW' : s W' = []) (hN : s N = []) (hN' : s N' = [])
    (hOne : s One = []) (hC : s C = []) (hP : s P = enc (w+1) p) (hu : u.Clear s)
    (hT : s T = []) (hT' : s T' = []) :
    RunsLE (factorialsFlow u A X W W' N N' One C P T T') s
      (s[P ↦ enc (w+1) (p * ∏ t, ((Exec.tally (pick (Exec.core I) (Loop.tuple I j)) t).factorial : ℤ))])
      ((I.n + types (Exec.core I).length + 1) * (16*(w+1) + 23 + mulCost (w+1))) := by
  have r := factorialsFlow_runs u h w _ p hA hX hW hW' hN hN' hOne hC hP hu hT hT'
  rw [factProd_round] at r
  refine r.le ?_
  have := factorialsCost_le w (Loop.roundCensus I j)
  rwa [Loop.sum_roundCensus,Loop.length_roundCensus] at this

end HasseCounting.Stack.Term
