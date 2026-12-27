import HasseConsumer
import HasseGridSize

set_option maxRecDepth 8000

/-! The grid stage prefixed to the interpolation stage. The interpolation stage of
`HasseStage` is the grid stage of `gridOf_fixed`, the point evaluation at the retained
grid points with its array solves, and the Lagrange sum at zero. A **points stage** is
the last two: its flow starts from the store of a round with the grid's bits, sizes and
tables on stacks, the store that `gridOf_fixed` leaves, and leaves the word of the
interpolation value on its stack and every other stack as it found it. The grid stage
takes the core length and the number of labels from the order stage's stacks. So a
points stage gives an interpolation stage whose flow is the grid stage followed by the
points stage's flow. The grid stage costs a power of two in a polynomial of the core
length times the cube of `n+1`, so the interpolation stage inherits bounds of the
required shape and gives the headline with the consumer. What remains is the points
stage itself. -/
namespace HasseCounting.Stack.Points

open HasseVertexCoverFPT Odometer Arith Routines Loop Ctrl
open Layout Grid Minor Det Records
open CoMoMRecursiveEvaluator CoMoMGenericMinors

open Lean Elab Tactic Meta in
/-- `poly_le` on a goal freed of metadata wrappers. After a tactic proof in the context,
the goal carries a wrapper that hides every monomial from `poly_le`'s scan, so the scan
finds none and `linarith` lacks their nonnegativity. -/
elab "poly_le'" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let g' ← g.replaceTargetDefEq t.cleanupAnnotations
  replaceMainGoal [g']
  evalTactic (← `(tactic| poly_le))

/-! ### Bounds on the costs of the grid stage -/

section Bounds

/-- The exponential factor of the minor tests of a table of `c` columns: a determinant
of order `c+1` has at most `(c+1)^(c+1)` terms, and the tests of a round build tables
of at most `c+2` rows and columns. -/
def expl (c : ℕ) : ℕ := ((c+1)^(c+1)+1)*(c+2)^7

theorem expl_pos (c : ℕ) : 1 ≤ expl c := by
  have h1 : 1 ≤ (c+1)^(c+1) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (c+2)^7 := Nat.one_le_pow _ _ (by omega)
  unfold expl
  exact Nat.mul_le_mul (show 1 ≤ (c+1)^(c+1)+1 by omega) h2

/-- Doubling does not decrease. -/
theorem le_two_mul (a : ℕ) : a ≤ 2*a := by omega

theorem pow_succ_le (m : ℕ) : m^m ≤ (m+1)^(m+1) :=
  (Nat.pow_le_pow_left (Nat.le_succ m) m).trans
    (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ m))

theorem expl_mono {n c : ℕ} (h : n ≤ c) : expl n ≤ expl c := by
  unfold expl
  refine Nat.mul_le_mul (Nat.add_le_add_right ?_ 1) (Nat.pow_le_pow_left (by omega) 7)
  exact (Nat.pow_le_pow_left (by omega) (n+1)).trans
    (Nat.pow_le_pow_right (Nat.succ_pos c) (by omega))

/-- Powers of two multiply. -/
theorem two_pow_mul (a b : ℕ) : 2^a*2^b = 2^(a+b) := (pow_add 2 a b).symm

/-- A power of a natural number is below the power of two of the same multiple. -/
theorem le_two_pow (x a : ℕ) : x^a ≤ 2^(a*x) :=
  calc x^a ≤ (2^x)^a := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := x)).le a
    _ = 2^(x*a) := by rw [← pow_mul]
    _ = 2^(a*x) := by rw [Nat.mul_comm]

/-- The seventh power of `c+2` is below the exponential factor. -/
theorem pow_le_expl (c : ℕ) : (c+2)^7 ≤ expl c := by
  unfold expl
  calc (c+2)^7 = 1*(c+2)^7 := by ring
    _ ≤ ((c+1)^(c+1)+1)*(c+2)^7 := Nat.mul_le_mul_right _ (by
      have := Nat.one_le_pow (c+1) (c+1) (by omega)
      omega)

theorem bound_readCost (L W : ℕ) : Records.readCost L W ≤ 8*(L+1)*(W+1) := by
  unfold Records.readCost; poly_le

theorem bound_mulCost (w : ℕ) : mulCost w ≤ 5*(w+1)^2 := by
  unfold mulCost Mul.ticks; poly_le

theorem bound_stepCost (m W : ℕ) : Det.stepCost m W ≤ 2^7*(m+1)^2*(W+2)^2 := by
  unfold Det.stepCost Records.readCost mulCost Mul.ticks; poly_le

theorem bound_productCost (m W : ℕ) : Det.productCost m W ≤ 2^8*(m+1)^3*(W+2)^2 := by
  unfold Det.productCost Det.stepCost Records.readCost mulCost Mul.ticks; poly_le

theorem bound_signCost (m W : ℕ) : Det.signCost m W ≤ 2^7*(m+1)^3*(W+2)^2 := by
  unfold Det.signCost; poly_le

theorem bound_termCost (m W : ℕ) : Det.termCost m W ≤ 2^9*(m+1)^3*(W+2)^2 := by
  unfold Det.termCost Det.productCost Det.signCost Det.stepCost Records.readCost mulCost
    Mul.ticks
  poly_le

theorem bound_detCost (m W : ℕ) : Det.detCost m W ≤ 2^12*(m^m+1)*(m+1)^5*(W+2)^2 := by
  cases m with
  | zero =>
    simp [Det.detCost,Det.termCost,Det.productCost,Det.signCost,Det.stepCost,Records.readCost,
      mulCost,Mul.ticks]
    poly_le
  | succ m =>
    unfold Det.detCost Det.termCost Det.productCost Det.signCost Det.stepCost Records.readCost
      mulCost Mul.ticks
    rw [Nat.succ_sub_one]
    poly_le

theorem bound_detCost' (m W : ℕ) : Det.detCost m W ≤ 2^12*expl m*(W+2)^2 := by
  refine (bound_detCost m W).trans ?_
  have h1 : (m^m+1)*(m+1)^5 ≤ expl m := by
    refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (pow_succ_le m) 1)).trans ?_
    unfold expl
    refine Nat.mul_le_mul_left _ ?_
    exact (Nat.pow_le_pow_left (show m+1 ≤ m+2 by omega) 5).trans
      (Nat.pow_le_pow_right (n := m+2) (show 0 < m+2 by omega) (show 5 ≤ 7 by decide))
  calc 2^12*(m^m+1)*(m+1)^5*(W+2)^2 = (2^12*((m^m+1)*(m+1)^5))*(W+2)^2 := by ring
    _ ≤ (2^12*(expl m))*(W+2)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)

theorem bound_checkCost (n W : ℕ) : Minor.checkCost n W ≤ 2^13*expl n*(W+2)^2 := by
  have hr : (W+2)+2+(W+2)+(n*n*(W+1)+1)+(n+1) ≤ 2^12*(n+2)^7*(W+2)^2 := by poly_le
  have hr' : (W+2)+2+(W+2)+(n*n*(W+1)+1)+(n+1) ≤ 2^12*expl n*(W+2)^2 :=
    calc _ ≤ 2^12*(n+2)^7*(W+2)^2 := hr
      _ = (2^12*(n+2)^7)*(W+2)^2 := by ring
      _ ≤ (2^12*(expl n))*(W+2)^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (pow_le_expl n)) le_rfl
      _ = 2^12*expl n*(W+2)^2 := by ring
  calc Minor.checkCost n W
      = Det.detCost n W + ((W+2)+2+(W+2)+(n*n*(W+1)+1)+(n+1)) := by
        unfold Minor.checkCost; ring
    _ ≤ 2^12*expl n*(W+2)^2 + ((W+2)+2+(W+2)+(n*n*(W+1)+1)+(n+1)) :=
        Nat.add_le_add_right (bound_detCost' n W) _
    _ ≤ 2^12*expl n*(W+2)^2 + 2^12*expl n*(W+2)^2 := Nat.add_le_add_left hr' _
    _ = 2^13*expl n*(W+2)^2 := by ring

theorem bound_entryCost (L W : ℕ) : Minor.entryCost L W ≤ 2^4*(L+1)*(W+2) := by
  unfold Minor.entryCost Records.readCost; poly_le

theorem bound_columnCost (n L W : ℕ) : Minor.columnCost n L W ≤ 2^6*(n+1)*(L+1)*(W+2) := by
  unfold Minor.columnCost Minor.entryCost Records.readCost; poly_le

theorem bound_buildCost (nc nr L W : ℕ) :
    Minor.buildCost nc nr L W ≤ 2^8*(nc+1)*(nr+1)*(L+1)*(W+2) := by
  unfold Minor.buildCost Minor.columnCost Minor.entryCost Records.readCost; poly_le

theorem le_sq (W : ℕ) : W+2 ≤ (W+2)*(W+2) := by
  have h : (W+2)*(W+2) = (W+2)^2 := by ring
  rw [h]
  exact Ctrl.pow2_le (W+2)

theorem table_le_prod (c M : ℕ) : c*M+1 ≤ (c+1)*(M+1) := by poly_le

theorem sq_le_expl (n : ℕ) : (n+1)*(n+1) ≤ 2*expl n := by
  have h1 : (n+1)*(n+1) = (n+1)^2 := by ring
  rw [h1]
  calc (n+1)^2 ≤ (n+2)^7 :=
        (Nat.pow_le_pow_left (show n+1 ≤ n+2 by omega) 2).trans
          (Nat.pow_le_pow_right (n := n+2) (show 0 < n+2 by omega) (show 2 ≤ 7 by decide))
    _ ≤ expl n := pow_le_expl n
    _ ≤ 2*expl n := le_two_mul _

theorem prod_le_expl (n : ℕ) : (n+1)*(n+2) ≤ 2*expl (n+1) := by
  calc (n+1)*(n+2) ≤ (n+3)*(n+3) := Nat.mul_le_mul (show n+1 ≤ n+3 by omega) (show n+2 ≤ n+3 by omega)
    _ = (n+3)^2 := by ring
    _ ≤ (n+3)^7 :=
      Nat.pow_le_pow_right (n := n+3) (show 0 < n+3 by omega) (show 2 ≤ 7 by decide)
    _ ≤ expl (n+1) := pow_le_expl (n+1)
    _ ≤ 2*expl (n+1) := le_two_mul _

/-- A factor of one or more absorbs a square: `X ≤ X·Y·Z` for `Y, Z ≥ 1`. -/
theorem one_le_mul_mul {X Y Z : ℕ} (hY : 1 ≤ Y) (hZ : 1 ≤ Z) : X ≤ (Y*Z)*X :=
  calc X = 1*X := by ring
    _ ≤ (Y*Z)*X := Nat.mul_le_mul_right X (calc 1 = 1*1 := by ring
      _ ≤ Y*Z := Nat.mul_le_mul hY hZ)

/-- A bound by a multiple of `(c'+2)^7 (M+1) (W+2)^2` is a bound by the exponential factor
of `c'` columns with the table factors `(c+1)(M+1)`, once the multiple grows from `a` to `b`. -/
theorem rest_le {x a b c' c M W : ℕ} (hab : a ≤ b) (h : x ≤ a*(c'+2)^7*(M+1)*(W+2)^2) :
    x ≤ b*expl c'*(c+1)*(M+1)*(W+2)^2 :=
  calc x ≤ a*(c'+2)^7*(M+1)*(W+2)^2 := h
    _ = (a*(c'+2)^7)*((M+1)*(W+2)^2) := by ring
    _ ≤ (a*expl c')*((M+1)*(W+2)^2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (pow_le_expl c')) le_rfl
    _ = (a*(expl c'*1))*((M+1)*(W+2)^2) := by ring
    _ ≤ (a*(expl c'*(c+1)))*((M+1)*(W+2)^2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) le_rfl
    _ = a*(expl c'*(c+1)*(M+1)*(W+2)^2) := by ring
    _ ≤ b*(expl c'*(c+1)*(M+1)*(W+2)^2) := Nat.mul_le_mul_right _ hab
    _ = b*expl c'*(c+1)*(M+1)*(W+2)^2 := by ring

theorem bound_rawCost (n M c W : ℕ) :
    Minor.rawCost n M c W ≤ 2^14*expl n*(c+1)*(M+1)*(W+2)^2 := by
  have h1 : Minor.buildCost n n (c*M) W ≤ 2^9*expl n*(c+1)*(M+1)*(W+2)^2 := by
    refine (bound_buildCost n n (c*M) W).trans ?_
    calc 2^8*(n+1)*(n+1)*(c*M+1)*(W+2)
        = (2^8*((n+1)*(n+1)))*((c*M+1)*(W+2)) := by ring
      _ ≤ (2^8*(2*expl n))*((c+1)*(M+1)*((W+2)*(W+2))) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (sq_le_expl n))
          (Nat.mul_le_mul (table_le_prod c M) (le_sq W))
      _ = 2^9*expl n*(c+1)*(M+1)*(W+2)^2 := by ring
  have h2 : Minor.checkCost n W ≤ 2^13*expl n*(c+1)*(M+1)*(W+2)^2 := by
    refine (bound_checkCost n W).trans ?_
    calc 2^13*expl n*(W+2)^2 = (2^13*expl n)*((W+2)^2) := by ring
      _ ≤ (2^13*expl n)*((c+1)*(M+1)*(W+2)^2) :=
        Nat.mul_le_mul_left _ (one_le_mul_mul (Y := c+1) (Z := M+1) (by omega) (by omega))
      _ = _ := by ring
  have h3 : (2*n+2)+1 ≤ 2^12*expl n*(c+1)*(M+1)*(W+2)^2 :=
    rest_le (a := 2^12) (b := 2^12) (le_rfl) (by poly_le)
  have hs : 2^9*expl n*(c+1)*(M+1)*(W+2)^2 + 2^13*expl n*(c+1)*(M+1)*(W+2)^2 +
      2^12*expl n*(c+1)*(M+1)*(W+2)^2 ≤ 2^14*expl n*(c+1)*(M+1)*(W+2)^2 := by
    calc 2^9*expl n*(c+1)*(M+1)*(W+2)^2 + 2^13*expl n*(c+1)*(M+1)*(W+2)^2 +
        2^12*expl n*(c+1)*(M+1)*(W+2)^2 = (2^9+2^13+2^12)*(expl n*(c+1)*(M+1)*(W+2)^2) := by ring
      _ ≤ 2^14*(expl n*(c+1)*(M+1)*(W+2)^2) :=
        Nat.mul_le_mul_right _ (show 2^9+2^13+2^12 ≤ 2^14 by norm_num)
      _ = _ := by ring
  calc Minor.rawCost n M c W
      = (Minor.buildCost n n (c*M) W + Minor.checkCost n W) + ((2*n+2)+1) := by
        unfold Minor.rawCost Minor.checkCost; ring
    _ ≤ (2^9*expl n*(c+1)*(M+1)*(W+2)^2 + 2^13*expl n*(c+1)*(M+1)*(W+2)^2) +
        2^12*expl n*(c+1)*(M+1)*(W+2)^2 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ ≤ 2^14*expl n*(c+1)*(M+1)*(W+2)^2 := hs

theorem bound_augCost (n M c W : ℕ) :
    Minor.augCost n M c W ≤ 2^14*expl (n+1)*(c+1)*(M+1)*(W+2)^2 := by
  have h1 : Minor.buildCost n (n+1) (c*M) W ≤ 2^9*expl (n+1)*(c+1)*(M+1)*(W+2)^2 := by
    refine (bound_buildCost n (n+1) (c*M) W).trans ?_
    calc 2^8*(n+1)*(n+2)*(c*M+1)*(W+2)
        = (2^8*((n+1)*(n+2)))*((c*M+1)*(W+2)) := by ring
      _ ≤ (2^8*(2*expl (n+1)))*((c+1)*(M+1)*((W+2)*(W+2))) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (prod_le_expl n))
          (Nat.mul_le_mul (table_le_prod c M) (le_sq W))
      _ = 2^9*expl (n+1)*(c+1)*(M+1)*(W+2)^2 := by ring
  have h2 : Minor.checkCost (n+1) W ≤ 2^13*expl (n+1)*(c+1)*(M+1)*(W+2)^2 := by
    refine (bound_checkCost (n+1) W).trans ?_
    calc 2^13*expl (n+1)*(W+2)^2 = (2^13*expl (n+1))*((W+2)^2) := by ring
      _ ≤ (2^13*expl (n+1))*((c+1)*(M+1)*(W+2)^2) :=
        Nat.mul_le_mul_left _ (one_le_mul_mul (Y := c+1) (Z := M+1) (by omega) (by omega))
      _ = _ := by ring
  have h3 : 1 + (2*M+3) + (3*(W+1)+4 + (n*(3*(W+1)+5) + 1 + (n+1))) + ((2*n+2) + 1 + (M+1) + (2*M+3))
      ≤ 2^12*expl (n+1)*(c+1)*(M+1)*(W+2)^2 :=
    rest_le (a := 2^12) (b := 2^12) (c' := n+1) (le_rfl) (by poly_le)
  have hs : 2^9*expl (n+1)*(c+1)*(M+1)*(W+2)^2 + 2^13*expl (n+1)*(c+1)*(M+1)*(W+2)^2 +
      2^12*expl (n+1)*(c+1)*(M+1)*(W+2)^2 ≤ 2^14*expl (n+1)*(c+1)*(M+1)*(W+2)^2 := by
    calc 2^9*expl (n+1)*(c+1)*(M+1)*(W+2)^2 + 2^13*expl (n+1)*(c+1)*(M+1)*(W+2)^2 +
        2^12*expl (n+1)*(c+1)*(M+1)*(W+2)^2 = (2^9+2^13+2^12)*(expl (n+1)*(c+1)*(M+1)*(W+2)^2) := by ring
      _ ≤ 2^14*(expl (n+1)*(c+1)*(M+1)*(W+2)^2) :=
        Nat.mul_le_mul_right _ (show 2^9+2^13+2^12 ≤ 2^14 by norm_num)
      _ = _ := by ring
  calc Minor.augCost n M c W
      = (Minor.buildCost n (n+1) (c*M) W + Minor.checkCost (n+1) W) +
        (1 + (2*M+3) + (3*(W+1)+4 + (n*(3*(W+1)+5) + 1 + (n+1))) + ((2*n+2) + 1 + (M+1) + (2*M+3))) := by
          unfold Minor.augCost; ring
    _ ≤ (2^9*expl (n+1)*(c+1)*(M+1)*(W+2)^2 + 2^13*expl (n+1)*(c+1)*(M+1)*(W+2)^2) +
        2^12*expl (n+1)*(c+1)*(M+1)*(W+2)^2 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ ≤ 2^14*expl (n+1)*(c+1)*(M+1)*(W+2)^2 := hs

theorem bound_augsCost (f n M c W : ℕ) :
    Minor.augsCost f n M c W ≤ 2^15*(f+1)*expl (n+1)*(c+1)*(M+1)*(W+2)^2 := by
  have hr : f + 1 + (f*(2*M+4)+1) ≤ (2^12*(f+1))*expl (n+1)*(c+1)*(M+1)*(W+2)^2 :=
    rest_le (a := 2^12*(f+1)) (b := 2^12*(f+1)) (c' := n+1) (le_rfl) (by poly_le)
  calc Minor.augsCost f n M c W
      = f*Minor.augCost n M c W + (f + 1 + (f*(2*M+4)+1)) := by unfold Minor.augsCost; ring
    _ ≤ f*(2^14*expl (n+1)*(c+1)*(M+1)*(W+2)^2) +
        (2^12*(f+1))*expl (n+1)*(c+1)*(M+1)*(W+2)^2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (bound_augCost n M c W)) hr
    _ = (2^14*f + 2^12*(f+1))*(expl (n+1)*(c+1)*(M+1)*(W+2)^2) := by ring
    _ ≤ (2^15*(f+1))*(expl (n+1)*(c+1)*(M+1)*(W+2)^2) :=
        Nat.mul_le_mul_right _ (show 2^14*f + 2^12*(f+1) ≤ 2^15*(f+1) by norm_num; omega)
    _ = 2^15*(f+1)*expl (n+1)*(c+1)*(M+1)*(W+2)^2 := by ring

theorem bound_testsCost (M c W : ℕ) :
    Minor.testsCost M c W ≤ 2^17*(c+1)^2*(M+1)^2*expl (c+1)*(W+2)^2 := by
  unfold Minor.testsCost
  calc ∑ n ∈ Finset.range (c+1), (Minor.rawCost n M c W + Minor.augsCost M n M c W)
      ≤ ∑ _n ∈ Finset.range (c+1), 2^16*(M+1)*expl (c+1)*(c+1)*(M+1)*(W+2)^2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn' : n < c+1 := Finset.mem_range.mp hn
        have m1 : expl n ≤ expl (c+1) := expl_mono (by omega)
        have m2 : expl (n+1) ≤ expl (c+1) := expl_mono (by omega)
        have h1 : Minor.rawCost n M c W ≤ 2^14*(M+1)*expl (c+1)*(c+1)*(M+1)*(W+2)^2 := by
          refine (bound_rawCost n M c W).trans ?_
          calc 2^14*expl n*(c+1)*(M+1)*(W+2)^2
              = (2^14*((c+1)*(M+1)*(W+2)^2))*expl n := by ring
            _ ≤ (2^14*((c+1)*(M+1)*(W+2)^2))*(expl (c+1)*(M+1)) :=
              Nat.mul_le_mul (le_refl _) (calc expl n ≤ expl (c+1) := m1
                _ ≤ expl (c+1)*(M+1) := Nat.le_mul_of_pos_right _ (by omega))
            _ = 2^14*(M+1)*expl (c+1)*(c+1)*(M+1)*(W+2)^2 := by ring
        have h2 : Minor.augsCost M n M c W ≤ 2^15*(M+1)*expl (c+1)*(c+1)*(M+1)*(W+2)^2 := by
          refine (bound_augsCost M n M c W).trans ?_
          calc 2^15*(M+1)*expl (n+1)*(c+1)*(M+1)*(W+2)^2
              = (2^15*((M+1)*(c+1)*(M+1)*(W+2)^2))*expl (n+1) := by ring
            _ ≤ (2^15*((M+1)*(c+1)*(M+1)*(W+2)^2))*expl (c+1) :=
              Nat.mul_le_mul (le_refl _) m2
            _ = _ := by ring
        linarith
    _ = 2^16*((c+1)^2*(M+1)^2*expl (c+1)*(W+2)^2) := by
        rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
        ring
    _ ≤ 2^17*((c+1)^2*(M+1)^2*expl (c+1)*(W+2)^2) :=
      Nat.mul_le_mul_right _ (show 2^16 ≤ 2^17 by norm_num)
    _ = 2^17*(c+1)^2*(M+1)^2*expl (c+1)*(W+2)^2 := by ring

theorem bound_splitCost (c M : ℕ) : Minor.splitCost c M ≤ 2^8*(c+1)^2*(M+1)^2 := by
  unfold Minor.splitCost; poly_le

/-! #### Products with factors of at least one -/

/-- A product of two factors of at least one is at least one. -/
theorem one_le_mul2 {Y Z : ℕ} (hY : 1 ≤ Y) (hZ : 1 ≤ Z) : 1 ≤ Y*Z :=
  calc 1 = 1*1 := by ring
    _ ≤ Y*Z := Nat.mul_le_mul hY hZ

/-- A product of four factors of at least one is at least one. -/
theorem one_le_mul4 {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    1 ≤ a*b*c*d :=
  calc 1 = (1*1)*(1*1) := by ring
    _ ≤ (a*b)*(c*d) := Nat.mul_le_mul (one_le_mul2 ha hb) (one_le_mul2 hc hd)
    _ = a*b*c*d := by ring

/-- A number of at least one doubles when one is added. -/
theorem succ_le_two_mul {X : ℕ} (h : 1 ≤ X) : X + 1 ≤ 2*X := by omega

/-- Multiplying by a factor of at least one does not decrease. -/
theorem absorb {X Y : ℕ} (h : 1 ≤ Y) : X ≤ Y*X :=
  calc X = 1*X := by ring
    _ ≤ Y*X := Nat.mul_le_mul_right X h

/-- A multiple of a smaller power is a multiple of the larger power times any factor of
at least one. -/
theorem pow_absorb {c X Y a b : ℕ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hab : a ≤ b) :
    c*X^a ≤ c*X^b*Y :=
  (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hX hab)).trans (Nat.le_mul_of_pos_right _ hY)

/-! #### The minor sweep and the grid filter -/

/-- The exponential factor of `c+1` columns is at least `2^12`. -/
theorem expl_ge (c : ℕ) : 2^12 ≤ expl (c+1) := by
  unfold expl
  have h1 : 2 ≤ (c+2)^(c+2)+1 :=
    calc 2 = 1+1 := by ring
      _ ≤ (c+2)^(c+2)+1 := Nat.add_le_add_right (Nat.one_le_pow (c+2) (c+2) (Nat.succ_pos (c+1))) _
  have h2 : 2^11 ≤ (c+3)^7 :=
    (show 2^11 ≤ 3^7 by decide).trans (Nat.pow_le_pow_left (show 3 ≤ c+3 by omega) 7)
  calc 2^12 = 2*2^11 := by ring
    _ ≤ ((c+2)^(c+2)+1)*(c+3)^7 := Nat.mul_le_mul h1 h2

/-- The envelope of the tests of one round of the minor sweep: the square of the table
factors, the exponential factor of the columns and the square of the width. -/
def roundEnv (M c W : ℕ) : ℕ := (c+1)^2*(M+1)^2*expl (c+1)*(W+2)^2

theorem roundEnv_pos (M c W : ℕ) : 1 ≤ roundEnv M c W :=
  one_le_mul4 (Nat.one_le_pow 2 (c+1) (by omega)) (Nat.one_le_pow 2 (M+1) (by omega))
    (expl_pos (c+1)) (Nat.one_le_pow 2 (W+2) (by omega))

/-- A multiple of `(c+1)(M+1)(W+2)^2` is a multiple of the envelope. -/
theorem table_le_roundEnv {x : ℕ} (M c W : ℕ) :
    x*((c+1)*(M+1))*(W+2)^2 ≤ x*roundEnv M c W := by
  calc x*((c+1)*(M+1))*(W+2)^2 = (x*((c+1)*(M+1)))*(W+2)^2 := by ring
    _ ≤ (x*((c+1)^2*(M+1)^2))*(W+2)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Ctrl.pow2_le (c+1)) (Ctrl.pow2_le (M+1))))
    _ = (x*(((c+1)^2*(M+1)^2)*1))*(W+2)^2 := by ring
    _ ≤ (x*(((c+1)^2*(M+1)^2)*expl (c+1)))*(W+2)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (expl_pos (c+1))))
    _ = x*((((c+1)^2*(M+1)^2)*expl (c+1))*(W+2)^2) := by ring
    _ = x*roundEnv M c W := rfl

/-- A multiple of `(c+1)(M+1)` is a multiple of the envelope. -/
theorem factors_le_roundEnv {x : ℕ} (M c W : ℕ) :
    x*(c+1)*(M+1) ≤ x*roundEnv M c W := by
  calc x*(c+1)*(M+1) = x*((c+1)*(M+1)) := by ring
    _ ≤ x*((c+1)^2*(M+1)^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Ctrl.pow2_le (c+1)) (Ctrl.pow2_le (M+1)))
    _ = x*(((c+1)^2*(M+1)^2)*1) := by ring
    _ ≤ x*(((c+1)^2*(M+1)^2)*expl (c+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (expl_pos (c+1)))
    _ = x*((((c+1)^2*(M+1)^2)*expl (c+1))*1) := by ring
    _ ≤ x*((((c+1)^2*(M+1)^2)*expl (c+1))*((W+2)^2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (W+2) (by omega)))
    _ = x*roundEnv M c W := rfl

/-- A small multiple of `(c+1)(M+1)` is below the envelope. -/
theorem small_factors_le_roundEnv (M c W : ℕ) :
    2^6*(c+1)*(M+1) ≤ roundEnv M c W := by
  have hexpl : 2^6 ≤ expl (c+1)*(W+2)^2 := le_trans (show 2^6 ≤ 2^12 by norm_num)
    (le_trans (expl_ge c)
      (show expl (c+1) ≤ expl (c+1)*(W+2)^2 from Nat.le_mul_of_pos_right _ (by
        exact Nat.pow_pos (by omega))))
  calc 2^6*(c+1)*(M+1) = (2^6)*((c+1)*(M+1)) := by ring
    _ ≤ (expl (c+1)*(W+2)^2)*((c+1)*(M+1)) := Nat.mul_le_mul_right _ hexpl
    _ = (expl (c+1))*(((c+1)*(M+1))*(W+2)^2) := by ring
    _ ≤ (expl (c+1))*(((c+1)^2*(M+1)^2)*(W+2)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Ctrl.pow2_le (c+1)) (Ctrl.pow2_le (M+1))))
    _ = ((c+1)^2*(M+1)^2*expl (c+1))*(W+2)^2 := by ring
    _ = roundEnv M c W := rfl

/-- A small multiple of `(c+1)(M+1)(W+2)^2` is below the envelope. -/
theorem small_table_le_roundEnv (M c W : ℕ) :
    2^12*((c+1)*(M+1))*(W+2)^2 ≤ roundEnv M c W := by
  calc 2^12*((c+1)*(M+1))*(W+2)^2 = (2^12)*(((c+1)*(M+1))*(W+2)^2) := by ring
    _ ≤ (expl (c+1))*(((c+1)*(M+1))*(W+2)^2) := Nat.mul_le_mul_right _ (expl_ge c)
    _ ≤ (expl (c+1))*(((c+1)^2*(M+1)^2)*(W+2)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Ctrl.pow2_le (c+1)) (Ctrl.pow2_le (M+1))))
    _ = ((c+1)^2*(M+1)^2*expl (c+1))*(W+2)^2 := by ring
    _ = roundEnv M c W := rfl

theorem bound_roundCost (M c W : ℕ) : Minor.roundCost M c W ≤ 2^18*roundEnv M c W := by
  have hr : (3*c+3) + 1 + ((c*(c*M+1)+1) + (M*(M+1)+1) + (M*(M+1)+1) + (c+1) + (M+1))
      ≤ 2^16*((c+1)^2*(M+1)^2) := by poly_le
  have hm : 2^8*((c+1)^2*(M+1)^2) + 2^16*((c+1)^2*(M+1)^2) ≤ 2^17*((c+1)^2*(M+1)^2) := by
    calc 2^8*((c+1)^2*(M+1)^2) + 2^16*((c+1)^2*(M+1)^2) = (2^8+2^16)*((c+1)^2*(M+1)^2) := by ring
      _ ≤ 2^17*((c+1)^2*(M+1)^2) := Nat.mul_le_mul_right _ (show 2^8+2^16 ≤ 2^17 by norm_num)
  have hq : 2^17*((c+1)^2*(M+1)^2) ≤ 2^17*roundEnv M c W := by
    refine Nat.mul_le_mul_left _ ?_
    unfold roundEnv
    calc (c+1)^2*(M+1)^2 = ((c+1)^2*(M+1)^2)*1 := by ring
      _ ≤ ((c+1)^2*(M+1)^2)*(expl (c+1)) := Nat.mul_le_mul_left _ (expl_pos (c+1))
      _ = (((c+1)^2*(M+1)^2)*expl (c+1))*1 := by ring
      _ ≤ (((c+1)^2*(M+1)^2)*expl (c+1))*((W+2)^2) :=
          Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (W+2) (by omega))
  have h1 : Minor.splitCost c M ≤ 2^8*((c+1)^2*(M+1)^2) := by
    calc Minor.splitCost c M ≤ 2^8*(c+1)^2*(M+1)^2 := bound_splitCost c M
      _ = 2^8*((c+1)^2*(M+1)^2) := by ring
  calc Minor.roundCost M c W
      = (Minor.splitCost c M + ((3*c+3) + 1 + ((c*(c*M+1)+1) + (M*(M+1)+1) + (M*(M+1)+1) + (c+1) + (M+1)))) +
        Minor.testsCost M c W := by unfold Minor.roundCost; ring
    _ ≤ (2^8*((c+1)^2*(M+1)^2) + 2^16*((c+1)^2*(M+1)^2)) + Minor.testsCost M c W := by
        linarith
    _ ≤ 2^17*((c+1)^2*(M+1)^2) + Minor.testsCost M c W := Nat.add_le_add_right hm _
    _ ≤ 2^17*roundEnv M c W + 2^17*(c+1)^2*(M+1)^2*expl (c+1)*(W+2)^2 :=
        Nat.add_le_add hq (bound_testsCost M c W)
    _ = 2^18*roundEnv M c W := by unfold roundEnv; ring

theorem bound_minorsCost (M c W : ℕ) :
    Minor.minorsCost M c W ≤ 2^20*2^(c+M)*roundEnv M c W := by
  have hP := small_factors_le_roundEnv M c W
  have hr : Minor.roundCost M c W + ((c+M)*(2*2+6)+5) ≤ 2*(2^18*roundEnv M c W) := by
    have h2 : (c+M)*(2*2+6)+5 ≤ roundEnv M c W :=
      (show (c+M)*(2*2+6)+5 ≤ 2^6*(c+1)*(M+1) by poly_le).trans hP
    have h3 : 2^18*roundEnv M c W + roundEnv M c W ≤ 2^18*roundEnv M c W + 2^18*roundEnv M c W :=
      Nat.add_le_add_left (absorb (Y := 2^18) (by norm_num)) _
    linarith [bound_roundCost M c W, h2, h3]
  have hs : 1 + (2*c+2) + (2*M+2) + (2*(c+M)+2+((c+M)*(2*(2-1)+4)+1)) + 1 +
      ((c+M)*(1+1)+1) + 2 + (c+M+1) ≤ roundEnv M c W :=
    (show _ ≤ 2^6*(c+1)*(M+1) by poly_le).trans hP
  have htwo : roundEnv M c W ≤ 2^(c+M)*roundEnv M c W := absorb (Nat.one_le_two_pow)
  calc Minor.minorsCost M c W
      = (1 + (2*c+2) + (2*M+2) + (2*(c+M)+2+((c+M)*(2*(2-1)+4)+1)) + 1 +
          ((c+M)*(1+1)+1) + 2 + (c+M+1)) +
        (2^(c+M)*(Minor.roundCost M c W+((c+M)*(2*2+6)+5))) := by
          unfold Minor.minorsCost; ring
    _ ≤ roundEnv M c W + (2^(c+M)*(2*(2^18*roundEnv M c W))) :=
        Nat.add_le_add hs (Nat.mul_le_mul_left _ hr)
    _ = roundEnv M c W + (2*2^18)*(2^(c+M)*roundEnv M c W) := by ring
    _ ≤ 2^(c+M)*roundEnv M c W + (2*2^18)*(2^(c+M)*roundEnv M c W) :=
        Nat.add_le_add_right htwo _
    _ = (1+2*2^18)*(2^(c+M)*roundEnv M c W) := by ring
    _ ≤ 2^20*(2^(c+M)*roundEnv M c W) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2^20*2^(c+M)*roundEnv M c W := by ring

theorem bound_gridRoundCost (M c W : ℕ) :
    Grid.gridRoundCost M c W ≤ 2^21*2^(c+M)*roundEnv M c W := by
  have hP : 2^12*((c+1)*(M+1))*(W+2)^2 ≤ 2^(c+M)*roundEnv M c W :=
    (small_table_le_roundEnv M c W).trans (absorb (Nat.one_le_two_pow))
  have hP3 : 2^3*2^(c+M)*(c+1)*(M+1)*(W+2)^2 ≤ 2^3*(2^(c+M)*roundEnv M c W) := by
    have h := table_le_roundEnv M c W (x := 2^3*2^(c+M))
    calc 2^3*2^(c+M)*(c+1)*(M+1)*(W+2)^2 = 2^3*2^(c+M)*((c+1)*(M+1))*(W+2)^2 := by ring
      _ ≤ (2^3*2^(c+M))*roundEnv M c W := h
      _ = 2^3*(2^(c+M)*roundEnv M c W) := by ring
  have hs : 2^(c+M)*(M+1)+1 ≤ 2^3*2^(c+M)*(c+1)*(M+1)*(W+2)^2 := by
    calc 2^(c+M)*(M+1)+1 ≤ 2^(c+M)*(M+1) + 2^(c+M)*1 :=
          Nat.add_le_add_left (show 1 ≤ 2^(c+M)*1 by rw [mul_one]; exact Nat.one_le_two_pow) _
      _ = 2^(c+M)*((M+1)+1) := by ring
      _ ≤ 2^3*2^(c+M)*(c+1)*(M+1)*(W+2)^2 := by poly_le
  have hm := bound_minorsCost M c W
  have hconst : c*M*(25*(W+1)+23)+2+2 ≤ 2^12*((c+1)*(M+1))*(W+2)^2 := by poly_le
  calc Grid.gridRoundCost M c W
      = Minor.minorsCost M c W + (c*M*(25*(W+1)+23)+2+2 + (2^(c+M)*(M+1)+1)) := by
        unfold Grid.gridRoundCost; ring
    _ ≤ 2^20*2^(c+M)*roundEnv M c W +
        (2^12*((c+1)*(M+1))*(W+2)^2 + 2^3*2^(c+M)*(c+1)*(M+1)*(W+2)^2) :=
        Nat.add_le_add hm (Nat.add_le_add hconst hs)
    _ ≤ 2^20*2^(c+M)*roundEnv M c W + (2^(c+M)*roundEnv M c W + 2^3*(2^(c+M)*roundEnv M c W)) :=
        Nat.add_le_add le_rfl (Nat.add_le_add hP hP3)
    _ = (2^20+1+2^3)*(2^(c+M)*roundEnv M c W) := by ring
    _ ≤ 2^21*(2^(c+M)*roundEnv M c W) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2^21*2^(c+M)*roundEnv M c W := by ring

theorem bound_filterCost (M c W G : ℕ) :
    Grid.filterCost M c W G ≤ 2^22*(G+1)*2^(c+M)*roundEnv M c W := by
  have hS := bound_gridRoundCost M c W
  have hA : ((c+1)*(M+1))*(W+2)^2 ≤ 2^(c+M)*roundEnv M c W := by
    have h := table_le_roundEnv M c W (x := 1)
    rw [one_mul,one_mul] at h
    exact h.trans (absorb (Nat.one_le_two_pow))
  have hR : 4*(c*M*(W+1)) + 2*G + 6 ≤ 2^3*(G+1)*(c+1)*(M+1)*(W+2)^2 := by poly_le
  have hR' : 4*(c*M*(W+1)) + 2*G + 6 ≤ 2^3*((G+1)*(2^(c+M)*roundEnv M c W)) := hR.trans (by
    calc 2^3*(G+1)*(c+1)*(M+1)*(W+2)^2 = (2^3*(G+1))*(((c+1)*(M+1))*(W+2)^2) := by ring
      _ ≤ (2^3*(G+1))*(2^(c+M)*roundEnv M c W) := Nat.mul_le_mul_left _ hA
      _ = 2^3*((G+1)*(2^(c+M)*roundEnv M c W)) := by ring)
  calc Grid.filterCost M c W G
      = G*(Grid.gridRoundCost M c W) + (4*(c*M*(W+1)) + 2*G + 6) := by
        unfold Grid.filterCost; ring
    _ ≤ G*(2^21*2^(c+M)*roundEnv M c W) + 2^3*((G+1)*(2^(c+M)*roundEnv M c W)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hS) hR'
    _ = (G*2^21)*(2^(c+M)*roundEnv M c W) + ((G+1)*2^3)*(2^(c+M)*roundEnv M c W) := by ring
    _ ≤ ((G+1)*2^21)*(2^(c+M)*roundEnv M c W) + ((G+1)*2^3)*(2^(c+M)*roundEnv M c W) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) le_rfl
    _ = (2^21+2^3)*((G+1)*(2^(c+M)*roundEnv M c W)) := by ring
    _ ≤ 2^22*((G+1)*(2^(c+M)*roundEnv M c W)) :=
        Nat.mul_le_mul_right _ (show 2^21+2^3 ≤ 2^22 by norm_num)
    _ = 2^22*(G+1)*2^(c+M)*roundEnv M c W := by ring

/-! #### The tables and the sizes -/

theorem bound_lbuild (M c e : ℕ) : Layout.buildCost M c e ≤ 4*(c+1)*(M+1)*(e+1) := by
  unfold Layout.buildCost; poly_le

theorem bound_divCost (x d : ℕ) : Layout.divCost x d ≤ 2^7*(x+1)*(d+1)^2 := by
  unfold Layout.divCost
  have h : x/d ≤ x := Nat.div_le_self x d
  have h2 : (x/d)*((d*(1+1)+d+2) + 1 + (3*d+3) + 1) ≤ x*((d*(1+1)+d+2) + 1 + (3*d+3) + 1) :=
    Nat.mul_le_mul_right _ h
  calc (3*d+3) + ((x/d)*((d*(1+1)+d+2) + 1 + (3*d+3) + 1) + 1)
      ≤ (3*d+3) + (x*((d*(1+1)+d+2) + 1 + (3*d+3) + 1) + 1) := by linarith
    _ ≤ 2^7*(x+1)*(d+1)^2 := by poly_le

theorem bound_decodeCost (p h : ℕ) : Layout.decodeCost p h ≤ 2^8*(p+1)*(h+2)^2 := by
  unfold Layout.decodeCost
  have hd : Layout.divCost (p-h) (h+1) ≤ 2^7*(p+1)*(h+2)^2 := by
    refine (bound_divCost (p-h) (h+1)).trans ?_
    calc 2^7*((p-h)+1)*((h+1)+1)^2 = (2^7*((h+1)+1)^2)*((p-h)+1) := by ring
      _ ≤ (2^7*((h+1)+1)^2)*(p+1) := Nat.mul_le_mul_left _ (show (p-h)+1 ≤ p+1 by omega)
      _ = 2^7*(p+1)*(h+2)^2 := by ring
  calc (2*p+2) + (h*(1+1)+h+2) + (2*h+2) + 1 + Layout.divCost (p-h) (h+1) + (h+2)
      ≤ (2*p+2) + (h*(1+1)+h+2) + (2*h+2) + 1 + 2^7*(p+1)*(h+2)^2 + (h+2) := by linarith [hd]
    _ ≤ 2^8*(p+1)*(h+2)^2 := by poly_le

theorem bound_slotCost (q : ℕ) : Layout.slotCost q ≤ 2^13*(q+1)^2 := by
  unfold Layout.slotCost
  have hd : Layout.divCost q 2 ≤ 2^11*(q+1) := by
    refine (bound_divCost q 2).trans ?_
    calc 2^7*(q+1)*((2:ℕ)+1)^2 = (2^7*9)*(q+1) := by ring
      _ ≤ 2^11*(q+1) := Nat.mul_le_mul_right _ (show 2^7*9 ≤ 2^11 by norm_num)
  calc (2*q+2) + 1 + 1 + Layout.divCost q 2 + 3
      ≤ (2*q+2) + 1 + 1 + 2^11*(q+1) + 3 := by linarith [hd]
    _ ≤ 2^13*(q+1)^2 := by poly_le

theorem bound_checksCost (a g h : ℕ) : Layout.checksCost a g h ≤ 2^4*(a+1)*(g+1)*(h+1) := by
  unfold Layout.checksCost; poly_le

theorem bound_coreCost (q p : ℕ) : Layout.coreCost q p ≤ 2^4*(q+1)*(p+1) := by
  unfold Layout.coreCost; poly_le

theorem bound_emitCost (W k : ℕ) (hk : k ≤ 3) : Layout.emitCost W k ≤ 2^4*(W+2)^2 := by
  unfold Layout.emitCost
  poly_le

/-- A bound on the zero-one entry, with `k ≤ 3` failures counted. -/
theorem bound_acceptCost (W h q p : ℕ) :
    Layout.acceptCost W h q p ≤ 2^11*(h+2)^2*(q+1)^2*(p+1)*(W+2)^2 := by
  have h1 := bound_decodeCost p h
  have h2 : Layout.slotCost q ≤ 2^13*(q+1)^2 := bound_slotCost q
  have h3 := bound_checksCost p q h
  have h4 := bound_coreCost q p
  have h5 := bound_emitCost W 3 (by decide)
  calc Layout.acceptCost W h q p
      = (3*h+3) + ((Layout.decodeCost p h + Layout.slotCost q + Layout.checksCost p q h +
        ((q+h+1)+(p+1)+2+(q+1))) + Layout.coreCost q p + 1) + Layout.emitCost W 3 := by
          unfold Layout.acceptCost; ring
    _ ≤ (3*h+3) + (((2^8*(p+1)*(h+2)^2) + (2^13*(q+1)^2) + (2^4*(p+1)*(q+1)*(h+1)) +
        ((q+h+1)+(p+1)+2+(q+1)) + (2^4*(q+1)*(p+1)) + 1)) + (2^4*(W+2)^2) := by
          linarith [h1,h2,h3,h4,h5]
    _ ≤ 2^11*(h+2)^2*(q+1)^2*(p+1)*(W+2)^2 := by poly_le

theorem bound_powCost (W q p : ℕ) :
    Layout.powCost W q p ≤ 2^8*(q+1)^2*(p+1)^2*(W+2)^2 := by
  unfold Layout.powCost mulCost Mul.ticks
  poly_le

theorem bound_countsCost (h : ℕ) : Layout.countsCost h ≤ 2^6*(h+1)^2 := by
  unfold Layout.countsCost; poly_le

theorem bound_tablesCost (W h : ℕ) :
    Layout.tablesCost W h ≤ 2^22*(h*(h+3)+1)^7*(W+2)^2 := by
  have hh : h+1 ≤ h*(h+3)+1 := by
    have := Nat.le_mul_of_pos_left h (show 0 < h+3 by omega)
    linarith
  have hM : 2*h+2+1 ≤ 3*(h*(h+3)+1) := by poly_le
  have hH : (h+2)^2 ≤ 4*(h*(h+3)+1)^2 := by
    calc (h+2)^2 = (h+2)*(h+2) := by ring
      _ ≤ (2*(h+1))*(2*(h+1)) :=
          Nat.mul_le_mul (show h+2 ≤ 2*(h+1) by omega) (show h+2 ≤ 2*(h+1) by omega)
      _ = 4*((h+1)*(h+1)) := by ring
      _ ≤ 4*((h*(h+3)+1)*(h*(h+3)+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hh)
      _ = 4*(h*(h+3)+1)^2 := by ring
  have hA : Layout.buildCost (2*h+2) (h*(h+3)) (Layout.acceptCost W h (2*h+2) (h*(h+3))) ≤
      2^21*(h*(h+3)+1)^7*(W+2)^2 := by
    have h2 : Layout.acceptCost W h (2*h+2) (h*(h+3))+1 ≤
        2*(2^11*(h+2)^2*(2*h+2+1)^2*(h*(h+3)+1)*(W+2)^2) :=
      (succ_le_two_mul (X := Layout.acceptCost W h (2*h+2) (h*(h+3)))
        (by unfold Layout.acceptCost; omega)).trans
        (Nat.mul_le_mul_left _ (bound_acceptCost W h (2*h+2) (h*(h+3))))
    refine (bound_lbuild _ _ _).trans ?_
    calc 4*((h*(h+3)+1))*((2*h+2+1))*(Layout.acceptCost W h (2*h+2) (h*(h+3))+1)
        ≤ 4*((h*(h+3)+1))*((2*h+2+1))*
          (2*(2^11*(h+2)^2*(2*h+2+1)^2*(h*(h+3)+1)*(W+2)^2)) := Nat.mul_le_mul_left _ h2
      _ = (2^14*(h+2)^2)*(((2*h+2+1)^3)*((h*(h+3)+1)^2))*(W+2)^2 := by ring
      _ ≤ (2^14*(4*(h*(h+3)+1)^2))*(((3*(h*(h+3)+1))^3)*((h*(h+3)+1)^2))*(W+2)^2 :=
        Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hH)
            (Nat.mul_le_mul (Nat.pow_le_pow_left hM 3) le_rfl)) (le_refl _)
      _ = (2^14*4*27)*(((h*(h+3)+1)^7)*((W+2)^2)) := by ring
      _ ≤ 2^21*(((h*(h+3)+1)^7)*((W+2)^2)) :=
        Nat.mul_le_mul_right _ (show 2^14*4*27 ≤ 2^21 by norm_num)
      _ = 2^21*(h*(h+3)+1)^7*(W+2)^2 := by ring
  have hB : Layout.buildCost (2*h+2) (h*(h+3)) (Layout.powCost W (2*h+2) (h*(h+3))) ≤
      2^16*(h*(h+3)+1)^7*(W+2)^2 := by
    have h2 : Layout.powCost W (2*h+2) (h*(h+3))+1 ≤
        2*(2^8*(2*h+2+1)^2*(h*(h+3)+1)^2*(W+2)^2) :=
      (succ_le_two_mul (X := Layout.powCost W (2*h+2) (h*(h+3)))
        (by unfold Layout.powCost; omega)).trans
        (Nat.mul_le_mul_left _ (bound_powCost W (2*h+2) (h*(h+3))))
    have hA1 : 0 < h*(h+3)+1 := by omega
    refine (bound_lbuild _ _ _).trans ?_
    calc 4*((h*(h+3)+1))*((2*h+2+1))*(Layout.powCost W (2*h+2) (h*(h+3))+1)
        ≤ 4*((h*(h+3)+1))*((2*h+2+1))*
          (2*(2^8*(2*h+2+1)^2*(h*(h+3)+1)^2*(W+2)^2)) := Nat.mul_le_mul_left _ h2
      _ = (2^3*2^8)*(((2*h+2+1)^3)*((h*(h+3)+1)^3))*(W+2)^2 := by ring
      _ ≤ (2^3*2^8)*(((3*(h*(h+3)+1))^3)*((h*(h+3)+1)^3))*(W+2)^2 :=
        Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hM 3) le_rfl)) le_rfl
      _ = (2^3*2^8*27)*(((h*(h+3)+1)^6)*((W+2)^2)) := by ring
      _ ≤ 2^16*(((h*(h+3)+1)^6)*((W+2)^2)) :=
        Nat.mul_le_mul_right _ (show 2^3*2^8*27 ≤ 2^16 by norm_num)
      _ ≤ 2^16*(((h*(h+3)+1)^7)*((W+2)^2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega)))
      _ = 2^16*(h*(h+3)+1)^7*(W+2)^2 := by ring
  have hC : Layout.countsCost h ≤ 2^6*(h*(h+3)+1)^7*(W+2)^2 :=
    (bound_countsCost h).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2)).trans
        (pow_absorb (by omega) (Nat.one_le_pow 2 (W+2) (by omega)) (by omega)))
  calc Layout.tablesCost W h
      = Layout.countsCost h + (Layout.buildCost (2*h+2) (h*(h+3))
          (Layout.acceptCost W h (2*h+2) (h*(h+3))) +
        Layout.buildCost (2*h+2) (h*(h+3)) (Layout.powCost W (2*h+2) (h*(h+3)))) := by
          unfold Layout.tablesCost; ring
    _ ≤ 2^6*(h*(h+3)+1)^7*(W+2)^2 + (2^21*(h*(h+3)+1)^7*(W+2)^2 +
        2^16*(h*(h+3)+1)^7*(W+2)^2) := Nat.add_le_add hC (Nat.add_le_add hA hB)
    _ = (2^6+2^21+2^16)*((h*(h+3)+1)^7*(W+2)^2) := by ring
    _ ≤ 2^22*((h*(h+3)+1)^7*(W+2)^2) :=
      Nat.mul_le_mul_right _ (show 2^6+2^21+2^16 ≤ 2^22 by norm_num)
    _ = 2^22*(h*(h+3)+1)^7*(W+2)^2 := by ring

/-! #### The sizes -/

theorem bound_mulUCost (x y : ℕ) : Layout.mulUCost x y ≤ 2^3*(x+1)*(y+1) := by
  unfold Layout.mulUCost; poly_le

theorem bound_pow2Cost (e : ℕ) : Layout.pow2Cost e ≤ 2^4*(e+1)*2^e := by
  unfold Layout.pow2Cost Layout.dblCost
  have h : e+1 ≤ 2^e := by
    have := Nat.lt_two_pow_self (n := e)
    omega
  poly_le'

theorem bound_pointsCost (ρ m n : ℕ) :
    Layout.pointsCost ρ m n ≤ 2^12*(ρ+1)^2*(m+1)^2*(2^(m+ρ)+1)*(n+1) := by
  have h1 : Layout.pow2Cost (m+ρ) ≤ 2^4*(m+1)*(ρ+1)*2^(m+ρ) := by
    refine (bound_pow2Cost (m+ρ)).trans ?_
    calc 2^4*(m+ρ+1)*2^(m+ρ) ≤ 2^4*((m+1)*(ρ+1))*2^(m+ρ) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by poly_le))
      _ = 2^4*(m+1)*(ρ+1)*2^(m+ρ) := by ring
  have h3 := bound_mulUCost (m+1) m
  have h4 := bound_mulUCost ((m+1)*m) (2^(m+ρ))
  have h5 := bound_mulUCost ρ ((m+1)*m*2^(m+ρ))
  -- the polynomial envelope of the bound, in the power of two as a free variable
  have main : ∀ X : ℕ,
      (2*ρ+2) + (2*m+2) + 2^4*(m+1)*(ρ+1)*X + (m+ρ+1) + (2*m+2) + 1 + 2^3*(m+1+1)*(m+1) +
        (m+2) + 2^3*((m+1)*m+1)*(X+1) + ((m+1)*m+1) + (X+1) +
        2^3*(ρ+1)*(((m+1)*m*X)+1) + ((m+1)*m*X+1) + (2*n+2) + 1 ≤
      2^12*(ρ+1)^2*(m+1)^2*(X+1)*(n+1) := by
    intro X
    poly_le
  unfold Layout.pointsCost Layout.pointSizeCharge
  refine le_trans (le_trans ?_ (main (2^(m+ρ)))) (le_of_eq rfl)
  gcongr

theorem bound_widthCost (ρ m g : ℕ) : Layout.widthCost ρ m g ≤ 2^5*(ρ+1)^2*(m+1)*(g+1) := by
  unfold Layout.widthCost Layout.mulUCost; poly_le

theorem bound_typesCost (h : ℕ) : Layout.typesCost h ≤ 2^5*(h+1)^2 := by
  unfold Layout.typesCost Layout.mulUCost; poly_le

theorem bound_slotsCost (h : ℕ) : Layout.slotsCost h ≤ 2^3*(h+1) := by
  unfold Layout.slotsCost; poly_le

theorem points_ge (h n : ℕ) : n ≤ points h n := by
  unfold points gridSize
  omega

/-- The small terms of the size flows below the square of the number of types. -/
theorem sizes_small_le (h : ℕ) :
    2^5*(h+1)^2 + 2^3*(h+1) + ((2*h+3) + (types h+1)) ≤ 2^7*(types h+1)^2 := by
  unfold types
  poly_le

/-- A product of three factors of at least one is positive. -/
theorem mul3_pos {B C D : ℕ} (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 1 ≤ D) : 0 < B*(C*D) :=
  Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))

/-- Three multiples of a number below one multiple. -/
theorem sum3_le {X : ℕ} : (2^7*X) + ((2^12*X) + (2^5*X)) ≤ 2^13*X := by
  rw [← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right X (by norm_num)

/-- The size flows at the envelope of the core length and the number of grid points:
the square of the number of types, the square of the number of slots, the power of two
of the slots and types, and the number of grid points. -/
theorem bound_sizesCost (h n : ℕ) :
    Layout.sizesCost h n ≤ 2^13*(types h+1)^2*(2*h+2+1)^2*(2^(2*h+2+types h)+1)*(points h n+1) := by
  have hX : 1 ≤ 2^(2*h+2+types h)+1 := Nat.le_add_left 1 _
  have hg : 1 ≤ points h n + 1 := Nat.le_add_left 1 _
  have hn : n+1 ≤ points h n + 1 := by
    have := points_ge h n
    omega
  have hB : 1 ≤ (2*h+2+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hE : 0 < (2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1)) := mul3_pos hB hX hg
  have hr : Layout.typesCost h + Layout.slotsCost h + ((2*h+3) + (types h+1)) ≤
      2^7*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1)))) := by
    calc Layout.typesCost h + Layout.slotsCost h + ((2*h+3) + (types h+1))
        ≤ 2^5*(h+1)^2 + 2^3*(h+1) + ((2*h+3) + (types h+1)) :=
          Nat.add_le_add (Nat.add_le_add (bound_typesCost h) (bound_slotsCost h)) le_rfl
      _ ≤ 2^7*(types h+1)^2 := sizes_small_le h
      _ ≤ 2^7*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1)))) :=
        Nat.mul_le_mul_left (2^7) (Nat.le_mul_of_pos_right ((types h+1)^2) hE)
  have h3' : Layout.pointsCost (types h) (2*h+2) n ≤
      2^12*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1)))) := by
    refine (bound_pointsCost (types h) (2*h+2) n).trans ?_
    calc 2^12*(types h+1)^2*(2*h+2+1)^2*(2^(2*h+2+types h)+1)*(n+1)
        = 2^12*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(n+1)))) := by ring
      _ ≤ 2^12*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1)))) :=
        Nat.mul_le_mul_left (2^12) (Nat.mul_le_mul_left ((types h+1)^2)
          (Nat.mul_le_mul_left ((2*h+2+1)^2)
            (Nat.mul_le_mul_left (2^(2*h+2+types h)+1) hn)))
  have h4' : Layout.widthCost (types h) (2*h+2) (points h n) ≤
      2^5*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1)))) := by
    refine (bound_widthCost (types h) (2*h+2) (points h n)).trans ?_
    calc 2^5*(types h+1)^2*(2*h+2+1)*(points h n+1)
        = 2^5*((types h+1)^2*(((2*h+2+1)*1)*(points h n+1))) := by ring
      _ ≤ 2^5*((types h+1)^2*(((2*h+2+1)^2*(2^(2*h+2+types h)+1))*(points h n+1))) :=
        Nat.mul_le_mul_left (2^5) (Nat.mul_le_mul_left ((types h+1)^2)
          (Nat.mul_le_mul_right (points h n+1)
            (Nat.mul_le_mul (pow2_le (2*h+2+1)) hX)))
      _ = _ := by ring
  have hs := sum3_le (X := (types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1))))
  calc Layout.sizesCost h n
      = (Layout.typesCost h + Layout.slotsCost h + ((2*h+3) + (types h+1))) +
        (Layout.pointsCost (types h) (2*h+2) n +
        Layout.widthCost (types h) (2*h+2) (points h n)) := by unfold Layout.sizesCost Layout.sizeCharge; ring
    _ ≤ 2^7*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1)))) +
        (2^12*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1)))) +
        2^5*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1))))) :=
      Nat.add_le_add hr (Nat.add_le_add h3' h4')
    _ ≤ 2^13*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1)))) := hs
    _ = 2^13*(types h+1)^2*(2*h+2+1)^2*(2^(2*h+2+types h)+1)*(points h n+1) := by ring

end Bounds

/-! ### The grid stage in a round -/

section Round

variable {K : Type} [DecidableEq K] {r : Loop.Reg → K} {ρ : Layout.Reg → K} {Wd Out : K}
  {scratch : List K}

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

open HasseCounting.Stack.Cons

section GridOn
variable {V : Type} [Fintype V]

/-- The store of the grid stage on the layout stacks: the number of grid points and the
width on their stacks, the counts, the two tables and the membership bits of the grid
of the core order `c` over `N` labels. -/
def gridOn (ρ : Layout.Reg → K) (c : List V) (N : ℕ) (s : Store K) : Store K :=
  (((((((s
    [ρ (.grid .G) ↦ unary (Layout.points c.length N)])
    [ρ .Wd ↦ unary (Layout.width c.length N + 1)])
    [ρ .Qc ↦ unary (2*c.length+2)])
    [ρ .Pc ↦ unary (c.length*(c.length+3))])
    [ρ .Dt ↦ (Minor.pTable (2*c.length+2) (c.length*(c.length+3))
      (Layout.width c.length N) (Grid.acceptZ c.length)).flatten])
    [ρ .Bt ↦ (Minor.pTable (2*c.length+2) (c.length*(c.length+3))
      (Layout.width c.length N) Grid.powerZ).flatten])
    [ρ (.grid .Mask) ↦ ((List.range (Layout.points c.length N)).map fun j : ℕ =>
      decide (((j : ℚ)+1) ∈ Exec.grid (HasseCounting.matrix (Exec.accept c))
        (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length))) N)).reverse])

/-- The grid stage of a core order leaves its grid store. -/
theorem gridOf_gridOn (hr : Function.Injective ρ) (c : List V) {s : Store K}
    (hs : Layout.Input ρ c.length (Fintype.card V) s) :
    RunsLE (Layout.gridOf ρ) s (gridOn ρ c (Fintype.card V) s)
      (Layout.gridOfCost c.length (Fintype.card V)) :=
  Layout.gridOf_fixed hr c hs

end GridOn

/-- The layout registers on a stage's stacks. The core length and the number of labels
are read from the order stage's own stacks, the length of the core and the width of the
labels; every other layout register is a scratch stack of the stage. -/
structure Mount (r : Loop.Reg → K) (ρ : Layout.Reg → K) (Wd Out : K) (scratch : List K) : Prop where
  /-- The layout registers have their own stacks. -/
  inj : Function.Injective ρ
  /-- The core length is the order stage's. -/
  core : ρ .H = r .size
  /-- The number of labels is the order stage's. -/
  labels : ρ .Nv = r .width
  /-- Every other layout register is a scratch stack. -/
  other : ∀ x, x ∉ [Layout.Reg.H,.Nv] → ρ x ∈ scratch
  /-- The bit length, the output and the scratch stacks are distinct. -/
  nodup : (Wd :: Out :: scratch).Nodup
  /-- They are not stacks of the order stage. -/
  ne_r : ∀ A ∈ Wd :: Out :: scratch, ∀ x, r x ≠ A

/-- The store of a round after the grid stage: the store of the round with the grid of
the round's core order on the layout stacks. -/
def gridded (r : Loop.Reg → K) (ρ : Layout.Reg → K) (I : Input) (j : ℕ) (Wd : K) (w : ℕ)
    (b : Store K) : Store K :=
  gridOn ρ (pick (Exec.core I) (Loop.tuple I j)) (Fintype.card (Vertex I)) (staged r I j Wd w b)

omit [DecidableEq K] in
theorem size_ne_census (hr : Function.Injective r) : r .size ≠ r .census :=
  fun e => (by decide : (Loop.Reg.size : Loop.Reg) ≠ Loop.Reg.census) (hr e)

omit [DecidableEq K] in
theorem width_ne_census (hr : Function.Injective r) : r .width ≠ r .census :=
  fun e => (by decide : (Loop.Reg.width : Loop.Reg) ≠ Loop.Reg.census) (hr e)

/-- The stacks of a round are those of the base store, apart from the census, the bit
length and the output. -/
theorem staged_other (I : Input) (j : ℕ) (Wd A : K) (w : ℕ)
    (b : Store K) (hA : ∀ x, r x ≠ A) (hW : A ≠ Wd) : staged r I j Wd w b A = b A := by
  simp only [staged]
  rw [Function.update_of_ne (Ne.symm (hA .census)), base_other r I j Wd w b hA hW]

theorem base_size (hr : Function.Injective r) (I : Input) (j : ℕ) (Wd : K) (w : ℕ)
    (b : Store K) (hW : ∀ x, r x ≠ Wd) :
    base r I j Wd w b (r .size) = unary (Exec.core I).length := by
  simp only [base]
  rw [Function.update_of_ne (hW .size), Function.update_of_ne (hr.ne (by decide)),
    Function.update_of_ne (hr.ne (by decide)), Function.update_self]

theorem base_labels (hr : Function.Injective r) (I : Input) (j : ℕ) (Wd : K) (w : ℕ)
    (b : Store K) (hW : ∀ x, r x ≠ Wd) :
    base r I j Wd w b (r .width) = unary I.n := by
  simp only [base]
  rw [Function.update_of_ne (hW .width), Function.update_of_ne (hr.ne (by decide)),
    Function.update_self]

theorem staged_core (hr : Function.Injective r) (I : Input) (j : ℕ) (Wd : K) (w : ℕ)
    (b : Store K) (hW : ∀ x, r x ≠ Wd) :
    staged r I j Wd w b (r .size) = unary (Exec.core I).length := by
  simp only [staged]
  rw [Function.update_of_ne (size_ne_census hr)]
  exact base_size hr I j Wd w b hW

theorem staged_labels (hr : Function.Injective r) (I : Input) (j : ℕ) (Wd : K) (w : ℕ)
    (b : Store K) (hW : ∀ x, r x ≠ Wd) : staged r I j Wd w b (r .width) = unary I.n := by
  simp only [staged]
  rw [Function.update_of_ne (width_ne_census hr)]
  exact base_labels hr I j Wd w b hW

/-- In a round, the grid stage runs from the order stage's core length and number of
labels and leaves the grid store, at the cost of the grid stage. -/
theorem grid_round (hr : Function.Injective r) (m : Mount r ρ Wd Out scratch) (I : Input) (j : ℕ)
    (w : ℕ) (b : Store K) (hb : ∀ A ∈ scratch, b A = []) :
    RunsLE (Layout.gridOf ρ) (staged r I j Wd w b) (gridded r ρ I j Wd w b)
      (Layout.gridOfCost (pick (Exec.core I) (Loop.tuple I j)).length (Fintype.card (Vertex I))) := by
  -- the start of the grid stage
  have hcore : staged r I j Wd w b (ρ .H) = unary (pick (Exec.core I) (Loop.tuple I j)).length := by
    rw [m.core, staged_core hr I j Wd w b (m.ne_r Wd (by simp)), ← Loop.length_tuple I j]
    exact congrArg unary (length_pick _ (Loop.tuple_lt I j)).symm
  have hlab : staged r I j Wd w b (ρ .Nv) = unary (Fintype.card (Vertex I)) := by
    rw [m.labels, staged_labels hr I j Wd w b (m.ne_r Wd (by simp)), vertex_card]
  have hempty : ∀ x, x ∉ [Layout.Reg.H,.Nv] → staged r I j Wd w b (ρ x) = [] := by
    intro x hx
    have hx' : ρ x ∈ scratch := m.other x hx
    rw [staged_other I j Wd (ρ x) w b
      (m.ne_r _ (List.mem_cons_of_mem Wd (List.mem_cons_of_mem Out hx'))) (fun e =>
        (List.nodup_cons.mp m.nodup).1 (List.mem_cons_of_mem Out (e ▸ hx')))]
    exact hb _ hx'
  exact gridOf_gridOn m.inj _ ⟨hcore, hlab, hempty⟩

/-! ### Points stages -/

/-- A **points stage** computes the interpolation value of the round's core order from
the grid. Its flow starts from the store of a round after the grid stage, with the bit
length on `Wd` and the output and scratch stacks empty, and leaves the word of the value
on `Out`, changing no other stack. -/
structure PointStage (K : Type) [DecidableEq K] (r : Loop.Reg → K) (ρ : Layout.Reg → K)
    (Wd Out : K) (width : ℕ → ℕ) : Type 1 where
  /-- The word of the interpolation value from the grid. -/
  flow : Flow K
  /-- A bound on the transitions of a round. -/
  cost : Input → ℕ
  /-- The stacks the flow uses besides `Out`: the layout stacks and its own. -/
  scratch : List K
  nodup : (Wd :: Out :: scratch).Nodup
  ne_r : ∀ A ∈ Wd :: Out :: scratch, ∀ x, r x ≠ A
  /-- The layout registers are mounted on the scratch stacks. -/
  mounts : Mount r ρ Wd Out scratch
  /-- In a round on a core order, the flow leaves the word of the interpolation value of
  that order and changes no other stack. -/
  runs : ∀ (I : Input) (j : ℕ), j < Loop.rounds I → Loop.valid I j = true →
      ∀ (b : Store K), (∀ A ∈ scratch, b A = []) → b Out = [] →
      RunsLE flow (gridded r ρ I j Wd (width I.n) b)
        ((staged r I j Wd (width I.n) b)
          [Out ↦ enc (width I.n) (interpNat (pick (Exec.core I) (Loop.tuple I j)))]) (cost I)

variable {width : ℕ → ℕ}

/-- The length of the round's core order is the length of the core. -/
theorem pick_length (I : Input) (j : ℕ) :
    (pick (Exec.core I) (Loop.tuple I j)).length = (Exec.core I).length :=
  (length_pick _ (Loop.tuple_lt I j)).trans (Loop.length_tuple I j)

/-- The flow of the interpolation stage of a points stage, and its bound: the grid stage,
then the points stage. -/
theorem interpOf_runs (p : PointStage K r ρ Wd Out width) (hr : Function.Injective r) (I : Input)
    (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) (b : Store K)
    (hb : ∀ A ∈ p.scratch, b A = []) (hOut : b Out = []) :
    RunsLE (.seq (Layout.gridOf ρ) p.flow) (staged r I j Wd (width I.n) b)
      ((staged r I j Wd (width I.n) b)
        [Out ↦ enc (width I.n) (interpNat (pick (Exec.core I) (Loop.tuple I j)))])
      (Layout.gridOfCost (Exec.core I).length I.n + p.cost I) := by
  have h1 := grid_round hr p.mounts I j (width I.n) b hb
  have h2 := p.runs I j hj hv b hb hOut
  have e : Layout.gridOfCost (pick (Exec.core I) (Loop.tuple I j)).length (Fintype.card (Vertex I)) =
      Layout.gridOfCost (Exec.core I).length I.n := by
    rw [pick_length I j, vertex_card]
  rw [e] at h1
  exact h1.seq h2

/-- Bundle the grid and point flows with their execution proofs. -/
def makeInterp (p : PointStage K r ρ Wd Out width) (hr : Function.Injective r)
    (widthFlow : Flow K) (widthCost : ℕ → ℕ)
    (width_runs : ∀ (n : ℕ) {s : Store K}, s (r .width) = unary n → s Wd = [] →
      (∀ A ∈ p.scratch, s A = []) →
      RunsLE widthFlow s (s[Wd ↦ unary (width n)]) (widthCost n))
    (width_pos : ∀ n, 1 ≤ width n) (count_lt : ∀ I : Input, count I < 2 ^ (width I.n)) :
    Interp K r Wd Out :=
  ⟨width, widthFlow, .seq (Layout.gridOf ρ) p.flow, widthCost,
    fun I => Layout.gridOfCost (Exec.core I).length I.n + p.cost I, p.scratch, p.nodup,
    p.ne_r, width_pos, count_lt, width_runs, interpOf_runs p hr⟩

/-- There is an interpolation stage of a points stage: its flow is the grid stage followed
by the points stage's flow, its scratch stacks are the points stage's, and its cost bound
adds the grid stage's. The bit length is laid down by the width flow supplied. -/
theorem interpOf (p : PointStage K r ρ Wd Out width) (hr : Function.Injective r)
    (widthFlow : Flow K) (widthCost : ℕ → ℕ)
    (width_runs : ∀ (n : ℕ) {s : Store K}, s (r .width) = unary n → s Wd = [] →
      (∀ A ∈ p.scratch, s A = []) →
      RunsLE widthFlow s (s[Wd ↦ unary (width n)]) (widthCost n))
    (width_pos : ∀ n, 1 ≤ width n) (count_lt : ∀ I : Input, count I < 2 ^ (width I.n)) :
    ∃ i : Interp K r Wd Out, i.width = width ∧ i.widthFlow = widthFlow ∧
      i.widthCost = widthCost ∧ i.scratch = p.scratch ∧
      i.flow = .seq (Layout.gridOf ρ) p.flow ∧
      ∀ I, i.cost I = Layout.gridOfCost (Exec.core I).length I.n + p.cost I :=
  ⟨makeInterp p hr widthFlow widthCost width_runs width_pos count_lt,
    rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

end Round

/-! ### The bit length of the interpolation stage -/

section Width

variable {K : Type} [DecidableEq K] {r : Loop.Reg → K} {ρ : Layout.Reg → K} {Wd Out : K}
  {scratch : List K}

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- The bit length of the words of the interpolation stage and of the accumulator: the
count is below `2^(n²+1)`, so it fits in `n²+2` bits. -/
def interpWidth (n : ℕ) : ℕ := n*n+2

theorem interpWidth_pos (n : ℕ) : 1 ≤ interpWidth n := by
  unfold interpWidth
  omega

theorem interpWidth_count (I : Input) : count I < 2 ^ (interpWidth I.n) := by
  unfold interpWidth
  exact (Cons.count_lt_two_pow I).trans_le
    (Nat.pow_le_pow_right (show 0 < 2 by omega) (show I.n * I.n + 1 ≤ I.n * I.n + 2 by omega))

/-- The bit length in unary on `Wd`, from the number of labels in unary on the width
stack of the order stage: a unary product and two more cells. -/
def interpWidthFlow (r : Loop.Reg → K) (ρ : Layout.Reg → K) (Wd : K) : Flow K :=
  .seq (copyAll (r .width) (ρ .X) (ρ .T))
    (.seq (mulU (ρ .X) (ρ .D) (r .width) Wd (ρ .T))
      (.seq (put Wd true) (.seq (put Wd true) (dropAll (ρ .X)))))

/-- A bound on the width flow. -/
def interpWidthCost (n : ℕ) : ℕ := (2*n+2) + mulUCost n n + 2 + (n+1)

theorem interpWidthCost_le (n : ℕ) : interpWidthCost n ≤ 2^4*(n+1)^2 := by
  unfold interpWidthCost mulUCost
  poly_le

theorem interpWidth_le (n : ℕ) : interpWidth n ≤ 2*(n+1)^2 := by
  unfold interpWidth
  poly_le

theorem interpWidthFlow_exact (m : Mount r ρ Wd Out scratch)
    (n : ℕ) {s : Store K} (hW : s (r .width) = unary n) (hWd : s Wd = [])
    (hX : s (ρ .X) = []) (hD : s (ρ .D) = []) (hT : s (ρ .T) = []) :
    Runs (interpWidthFlow r ρ Wd) s (s[Wd ↦ unary (interpWidth n)]) (interpWidthCost n) := by
  -- the five stacks are distinct
  have hρ : ∀ {a b : Layout.Reg}, a ≠ b → ρ a ≠ ρ b := fun h e => h (m.inj e)
  have scratch_mem : ∀ x ∈ [Layout.Reg.X,.D,.T], ρ x ∈ scratch := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact m.other _ (by decide)
  have mem : ∀ x ∈ [Layout.Reg.X,.D,.T], ρ x ∈ Wd :: Out :: scratch := fun x hx =>
    List.mem_cons_of_mem Wd (List.mem_cons_of_mem Out (scratch_mem x hx))
  -- apart from the output and the scratch stacks
  have hXWd : ρ .X ≠ Wd := fun e =>
    (List.nodup_cons.mp m.nodup).1 (List.mem_cons_of_mem Out (e ▸ scratch_mem .X (by simp)))
  have hDWd : ρ .D ≠ Wd := fun e =>
    (List.nodup_cons.mp m.nodup).1 (List.mem_cons_of_mem Out (e ▸ scratch_mem .D (by simp)))
  have hTWd : ρ .T ≠ Wd := fun e =>
    (List.nodup_cons.mp m.nodup).1 (List.mem_cons_of_mem Out (e ▸ scratch_mem .T (by simp)))
  -- and apart from each other
  have hXD : ρ .X ≠ ρ .D := hρ (by decide)
  have hXT : ρ .X ≠ ρ .T := hρ (by decide)
  have hDT : ρ .D ≠ ρ .T := hρ (by decide)
  -- and apart from the loop stacks
  have hXr : ρ .X ≠ r .width := Ne.symm (m.ne_r _ (mem .X (by simp)) .width)
  have hDr : ρ .D ≠ r .width := Ne.symm (m.ne_r _ (mem .D (by simp)) .width)
  have hTr : ρ .T ≠ r .width := Ne.symm (m.ne_r _ (mem .T (by simp)) .width)
  have hrWd : r .width ≠ Wd := m.ne_r Wd (by simp) .width
  add_symm_ne
  let s1 := s[ρ .X ↦ unary n]
  let s2 := s1[Wd ↦ unary (n*n)]
  let s3 := s2[Wd ↦ unary (n*n+1)]
  let s4 := s3[Wd ↦ unary (n*n+2)]
  let s5 := s4[ρ .X ↦ []]
  have c1 : Runs (copyAll (r .width) (ρ .X) (ρ .T)) s s1 (2*n+2) :=
    copyU_exact (by nodup_intro) (y := 0) hW (by simp [hX]) hT (by omega)
  have eD : s1 (ρ .D) = [] := (Function.update_of_ne (Ne.symm hXD) (unary n) s).trans hD
  have eW : s1 (r .width) = unary n := (Function.update_of_ne (Ne.symm hXr) (unary n) s).trans hW
  have eWd : s1 Wd = unary 0 := by
    have u0 : unary 0 = [] := rfl
    rw [u0]
    exact (Function.update_of_ne (Ne.symm hXWd) (unary n) s).trans hWd
  have eT : s1 (ρ .T) = [] := (Function.update_of_ne (Ne.symm hXT) (unary n) s).trans hT
  have c2 : Runs (mulU (ρ .X) (ρ .D) (r .width) Wd (ρ .T)) s1 s2 (mulUCost n n) :=
    mulU_exact' (by nodup_intro) (by simp [s1]) eD eW eWd eT (by omega)
  have c3 : Runs (put Wd true) s2 s3 1 := putU_exact (by simp [s2])
  have c4 : Runs (put Wd true) s3 s4 1 := putU_exact (by simp [s3])
  have eX4 : s4 (ρ .X) = unary n :=
    (Function.update_of_ne hXWd (unary (n*n+2)) s3).trans
      ((Function.update_of_ne hXWd (unary (n*n+1)) s2).trans
        ((Function.update_of_ne hXWd (unary (n*n)) s1).trans
          (Function.update_self (ρ .X) (unary n) s)))
  have c5 : Runs (dropAll (ρ .X)) s4 s5 (n+1) := dropU_exact eX4
  refine (c1.seq (c2.seq (c3.seq (c4.seq c5)))).congr ?_ (by simp only [interpWidthCost]; omega)
  funext k
  simp only [s5,s4,s3,s2,s1,interpWidth]
  chain_at k [Wd,ρ .X]

theorem interpWidthFlow_runs (m : Mount r ρ Wd Out scratch)
    (n : ℕ) {s : Store K} (hW : s (r .width) = unary n) (hWd : s Wd = [])
    (hX : s (ρ .X) = []) (hD : s (ρ .D) = []) (hT : s (ρ .T) = []) :
    RunsLE (interpWidthFlow r ρ Wd) s (s[Wd ↦ unary (interpWidth n)]) (interpWidthCost n) :=
  (interpWidthFlow_exact m n hW hWd hX hD hT).le le_rfl

/-- The width flow of the interpolation stage of a points stage, in the form the stage
asks for: from the number of labels on the width stack, with the scratch stacks empty. -/
theorem interpWidth_runs (p : PointStage K r ρ Wd Out interpWidth)
    (n : ℕ) {s : Store K} (hW : s (r .width) = unary n) (hWd : s Wd = [])
    (hempty : ∀ A ∈ p.scratch, s A = []) :
    RunsLE (interpWidthFlow r ρ Wd) s (s[Wd ↦ unary (interpWidth n)]) (interpWidthCost n) :=
  interpWidthFlow_runs p.mounts n hW hWd (hempty _ (p.mounts.other .X (by decide)))
    (hempty _ (p.mounts.other .D (by decide))) (hempty _ (p.mounts.other .T (by decide)))

end Width

/-! ### The cost of the grid stage within the uniform bound -/

section GridBound

/-- The number of types is at least one. -/
theorem types_pos (h : ℕ) : 1 ≤ types h := by
  unfold types
  have : 0 < (h+1)*(h+1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- A product of three factors of at least one is at least one. -/
theorem one_le_mul3 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) : 1 ≤ a*b*c :=
  le_of_eq (by ring) |>.trans (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)

/-- A product is below the power of two of the sum of its factors. -/
theorem mul_le_two_pow' (a b : ℕ) : a*b ≤ 2^(a+b) :=
  (Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.lt_two_pow_self.le)).trans_eq (two_pow_mul a b)

/-- A power of two dominates its successor's half: `2^e + 1 ≤ 2^(e+1)`. -/
theorem two_pow_succ_le (e : ℕ) : 2^e + 1 ≤ 2^(e+1) := by
  have h : 1 ≤ 2^e := Nat.one_le_two_pow
  calc 2^e + 1 ≤ 2^e + 2^e := by omega
    _ = 2^(e+1) := by rw [pow_succ]; ring

/-- Powers of two grow with their exponents. -/
theorem two_pow_mono {e f : ℕ} (h : e ≤ f) : 2^e ≤ 2^f :=
  Nat.pow_le_pow_right (by omega) h

/-- Two numbers below a power of two are below the next power. -/
theorem two_le_two_pow {a b e : ℕ} (h1 : a ≤ 2^e) (h2 : b ≤ 2^e) : a+b ≤ 2^(e+1) := by
  rw [pow_succ]
  omega

/-- Four numbers below a power of two are below the second next power. -/
theorem four_le_two_pow {a b c d e : ℕ} (h1 : a ≤ 2^e) (h2 : b ≤ 2^e) (h3 : c ≤ 2^e)
    (h4 : d ≤ 2^e) : a+b+c+d ≤ 2^(e+2) := by
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4).trans ?_
  rw [show 2^(e+2) = 2^e + 2^e + 2^e + 2^e by rw [pow_succ,pow_succ]; ring]

/-- Three numbers below a power of two are below the second next power. -/
theorem three_le_two_pow {a b c e : ℕ} (h1 : a ≤ 2^e) (h2 : b ≤ 2^e) (h3 : c ≤ 2^e) :
    a+b+c ≤ 2^(e+2) :=
  (Nat.le_add_right (a+b+c) (2^e)).trans (four_le_two_pow h1 h2 h3 le_rfl)

/-- A power of two times a power of two times a factor. -/
theorem pow2_2 (a b : ℕ) (X : ℕ) : 2^a*(2^b*X) = 2^(a+b)*X := by
  rw [← mul_assoc,two_pow_mul]

/-- The number of grid points in closed form. -/
theorem points_eq (h n : ℕ) :
    points h n = n + (types h)*((2*h+2+1)*(2*h+2)*2^((2*h+2)+(types h))) + 1 := by
  unfold points gridSize CoMoMParameterDegree.degreeBound
  rw [pow_add]
  ring

/-- The factor of the number of grid points in the width. -/
def widthFactor (h : ℕ) : ℕ :=
  (types h)*(2*h+2)*(types h) + (types h)*(types h) + 2*(types h) + 2

/-- The factor of the number of labels in the number of grid points. -/
def pointsFactor (h : ℕ) : ℕ :=
  2 + (types h)*(2*h+2+1)*(2*h+2)*2^((2*h+2)+(types h))

/-- The exponent of the binary length of the width factor. -/
def widthExp (h : ℕ) : ℕ := 2*(types h) + (2*h+2) + 2

/-- The exponent of the binary length of the points factor. -/
def pointsExp (h : ℕ) : ℕ := (types h) + (2*h+2+1) + (2*h+2) + ((2*h+2)+(types h)) + 1

theorem width_le (h n : ℕ) : Layout.width h n + 2 ≤ widthFactor h * (points h n + 1) := by
  have e1 : Layout.width h n + 2 = ((types h)*(2*h+2)*(types h) + (types h)*(points h n)) +
      ((types h)*(types h) + 2) := by
    unfold Layout.width
    ring
  calc Layout.width h n + 2 = ((types h)*(2*h+2)*(types h) + (types h)*(points h n)) +
        ((types h)*(types h) + 2) := e1
    _ ≤ ((types h)*(2*h+2)*(types h) + (widthFactor h)*(points h n)) +
        ((types h)*(types h) + 2*(types h) + 2) :=
      Nat.add_le_add
        (Nat.add_le_add le_rfl (Nat.mul_le_mul_right (points h n)
          (show types h ≤ widthFactor h by unfold widthFactor; omega)))
        (by omega)
    _ = widthFactor h * (points h n + 1) := by unfold widthFactor; ring

theorem points_le (h n : ℕ) : points h n + 1 ≤ (n+1) * pointsFactor h := by
  have hC : 1 ≤ (types h)*((2*h+2+1)*(2*h+2)*2^((2*h+2)+(types h))) :=
    one_le_mul2 (types_pos h)
      (one_le_mul3 (a := 2*h+2+1) (b := 2*h+2) (c := 2^((2*h+2)+(types h)))
        (by omega) (by omega) Nat.one_le_two_pow)
  rw [points_eq h n]
  calc n + (types h)*((2*h+2+1)*(2*h+2)*2^((2*h+2)+(types h))) + 1 + 1
      = n + ((types h)*((2*h+2+1)*(2*h+2)*2^((2*h+2)+(types h))) + 2) := by ring
    _ ≤ (n + (n + n*((types h)*((2*h+2+1)*(2*h+2)*2^((2*h+2)+(types h)))))) +
        ((types h)*((2*h+2+1)*(2*h+2)*2^((2*h+2)+(types h))) + 2) :=
      Nat.add_le_add_right (Nat.le_add_right n (n + n*((types h)*((2*h+2+1)*(2*h+2)*2^((2*h+2)+(types h)))))) _
    _ = (n+1) * (2 + (types h)*((2*h+2+1)*(2*h+2)*2^((2*h+2)+(types h)))) := by ring
    _ = (n+1) * pointsFactor h := by rw [pointsFactor]; ring

theorem widthFactor_le (h : ℕ) : widthFactor h ≤ 2^(widthExp h) := by
  have hρ : 1 ≤ types h := types_pos h
  have h1 : (types h)*(2*h+2)*(types h) ≤ 2^(2*(types h) + (2*h+2)) := by
    calc (types h)*(2*h+2)*(types h) = ((types h)*(2*h+2))*(types h) := by ring
      _ ≤ 2^((types h)+(2*h+2))*2^(types h) :=
        Nat.mul_le_mul (mul_le_two_pow' (types h) (2*h+2)) (Nat.lt_two_pow_self.le)
      _ = 2^(((types h)+(2*h+2))+(types h)) := two_pow_mul _ _
      _ ≤ 2^(2*(types h) + (2*h+2)) :=
        two_pow_mono (by unfold types at *; omega)
  have h2 : (types h)*(types h) ≤ 2^(2*(types h) + (2*h+2)) :=
    (mul_le_two_pow' (types h) (types h)).trans
      (two_pow_mono (show (types h)+(types h) ≤ 2*(types h) + (2*h+2) by omega))
  have h3 : 2*(types h) ≤ 2^(2*(types h) + (2*h+2)) := by
    refine le_trans ?_ (two_pow_mono (show (types h)+1 ≤ 2*(types h) + (2*h+2) by omega))
    calc 2*(types h) = (types h) + (types h) := by ring
      _ ≤ 2^(types h) + 2^(types h) := Nat.add_le_add (Nat.lt_two_pow_self.le) (Nat.lt_two_pow_self.le)
      _ = 2^((types h)+1) := by rw [pow_succ]; ring
  have h4 : (2:ℕ) ≤ 2^(2*(types h) + (2*h+2)) :=
    (two_pow_mono (show 1 ≤ 2*(types h) + (2*h+2) by omega)).trans_eq (by simp)
  unfold widthFactor widthExp
  exact four_le_two_pow h1 h2 h3 h4

theorem pointsFactor_le (h : ℕ) : pointsFactor h ≤ 2^(pointsExp h) := by
  have hρ : 1 ≤ types h := types_pos h
  have hX : (types h)*(2*h+2+1)*(2*h+2)*2^((2*h+2)+(types h)) ≤
      2^((types h) + (2*h+2+1) + (2*h+2) + ((2*h+2)+(types h))) := by
    calc (types h)*(2*h+2+1)*(2*h+2)*2^((2*h+2)+(types h))
        = (((types h)*(2*h+2+1))*(2*h+2))*2^((2*h+2)+(types h)) := by ring
      _ ≤ (2^((types h)+(2*h+2+1))*2^(2*h+2))*2^((2*h+2)+(types h)) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul (mul_le_two_pow' (types h) (2*h+2+1)) (Nat.lt_two_pow_self.le)) le_rfl
      _ = 2^((((types h)+(2*h+2+1))+(2*h+2))+((2*h+2)+(types h))) := by
        rw [two_pow_mul,two_pow_mul]
      _ = _ := by ring
  have h2 : (2:ℕ) ≤ 2^((types h) + (2*h+2+1) + (2*h+2) + ((2*h+2)+(types h))) :=
    (two_pow_mono (show 1 ≤ (types h) + (2*h+2+1) + (2*h+2) + ((2*h+2)+(types h)) by omega)).trans_eq
      (by simp)
  exact two_le_two_pow h2 hX

/-- The width and two more, below a power of two times the number of grid points. -/
theorem width_two_pow (h n : ℕ) : Layout.width h n + 2 ≤ 2^(widthExp h) * (points h n + 1) :=
  (width_le h n).trans (Nat.mul_le_mul_right _ (widthFactor_le h))

/-- The number of grid points and one, below a power of two times the number of labels
and one. -/
theorem points_two_pow (h n : ℕ) : points h n + 1 ≤ 2^(pointsExp h) * (n+1) := by
  refine (points_le h n).trans (Nat.mul_le_mul_left _ (pointsFactor_le h)) |>.trans_eq ?_
  ring

/-- The square of the width and two, below a power of two times the square of the number
of grid points and one. -/
theorem width_sq_two_pow (h n : ℕ) :
    (Layout.width h n + 2)^2 ≤ 2^(2*widthExp h) * (points h n + 1)^2 := by
  have h1 : (Layout.width h n + 2)^2 ≤ (2^(widthExp h) * (points h n + 1))^2 :=
    Nat.pow_le_pow_left (width_two_pow h n) 2
  calc (Layout.width h n + 2)^2 ≤ (2^(widthExp h) * (points h n + 1))^2 := h1
    _ = (2^(widthExp h)*2^(widthExp h)) * ((points h n + 1)*(points h n + 1)) := by ring
    _ = 2^(widthExp h + widthExp h) * (points h n + 1)^2 := by rw [two_pow_mul]; ring
    _ = 2^(2*widthExp h) * (points h n + 1)^2 := by rw [show widthExp h + widthExp h = 2*widthExp h by ring]

/-- The square of the number of grid points and one, below a power of two times the
square of the number of labels and one. -/
theorem points_sq_two_pow (h n : ℕ) :
    (points h n + 1)^2 ≤ 2^(2*pointsExp h) * (n+1)^2 := by
  have h1 : (points h n + 1)^2 ≤ (2^(pointsExp h) * (n+1))^2 :=
    Nat.pow_le_pow_left (points_two_pow h n) 2
  calc (points h n + 1)^2 ≤ (2^(pointsExp h) * (n+1))^2 := h1
    _ = (2^(pointsExp h)*2^(pointsExp h)) * ((n+1)*(n+1)) := by ring
    _ = 2^(pointsExp h + pointsExp h) * (n+1)^2 := by rw [two_pow_mul]; ring
    _ = 2^(2*pointsExp h) * (n+1)^2 := by rw [show pointsExp h + pointsExp h = 2*pointsExp h by ring]

/-- The exponential factor of the columns, below a power of two. -/
theorem expl_le (c : ℕ) : expl c ≤ 2^((c+2)*(c+2)+1+7*(c+3)) := by
  have h1 : (c+1)^(c+1)+1 ≤ 2^((c+1)*(c+1)+1) :=
    (Nat.add_le_add_right (le_two_pow (c+1) (c+1)) 1).trans (two_pow_succ_le ((c+1)*(c+1)))
  have h1' : (c+1)^(c+1)+1 ≤ 2^((c+2)*(c+2)+1) :=
    h1.trans (two_pow_mono (show (c+1)*(c+1)+1 ≤ (c+2)*(c+2)+1 by poly_le))

  have h2 : (c+2)^7 ≤ 2^(7*(c+3)) :=
    (le_two_pow (c+2) 7).trans (two_pow_mono (by omega))
  unfold expl
  calc ((c+1)^(c+1)+1)*(c+2)^7 ≤ 2^((c+2)*(c+2)+1) * 2^(7*(c+3)) := Nat.mul_le_mul h1' h2
    _ = 2^((c+2)*(c+2)+1+7*(c+3)) := two_pow_mul _ _

/-! #### The costs of the parts of the grid stage -/

/-- The exponent of the binary factor of the size flows. -/
def sizesExp (h : ℕ) : ℕ :=
  13 + 2*(types h+1) + 2*(2*h+2+1) + ((2*h+2+types h)+1) + pointsExp h

/-- The exponent of the binary factor of the table flows. -/
def tablesExp (h : ℕ) : ℕ :=
  22 + 7*(h*(h+3)+1) + 2*widthExp h + 2*pointsExp h

/-- The exponent of the binary factor of the exponential factor `expl c` of `c` columns. -/
def explExp (c : ℕ) : ℕ := (c+2)*(c+2)+1+7*(c+3)

/-- The exponent of the binary factor of the grid filter. -/
def filterExp (h : ℕ) : ℕ :=
  22 + pointsExp h + (h*(h+3)+(2*h+2)) + 2*(h*(h+3)+1) + 2*(2*h+2+1) +
    explExp (h*(h+3)+1) + (2*widthExp h + 2*pointsExp h)

theorem bound_sizesCost' (h n : ℕ) : Layout.sizesCost h n ≤ 2^(sizesExp h) * (n+1) := by
  refine (bound_sizesCost h n).trans ?_
  calc 2^13*(types h+1)^2*(2*h+2+1)^2*(2^(2*h+2+types h)+1)*(points h n+1)
      ≤ 2^13 * 2^(2*(types h+1)) * 2^(2*(2*h+2+1)) * 2^((2*h+2+types h)+1) *
        (2^(pointsExp h) * (n+1)) :=
      Ctrl.mul5_le le_rfl (le_two_pow (types h+1) 2) (le_two_pow (2*h+2+1) 2)
        (two_pow_succ_le (2*h+2+types h)) (points_two_pow h n)
    _ = (2^13 * (2^(2*(types h+1)) * (2^(2*(2*h+2+1)) * (2^((2*h+2+types h)+1) *
        (2^(pointsExp h) * (n+1)))))) := by ring
    _ = 2^(sizesExp h) * (n+1) := by
        rw [sizesExp]
        rw [pow2_2,pow2_2,pow2_2,pow2_2]

/-- The width and two more, squared, below a power of two times the square of the
number of labels and one. -/
theorem width_sq_labels (h n : ℕ) :
    (Layout.width h n + 2)^2 ≤ 2^(2*widthExp h + 2*pointsExp h) * (n+1)^2 := by
  calc (Layout.width h n + 2)^2 ≤ 2^(2*widthExp h) * (points h n + 1)^2 := width_sq_two_pow h n
    _ ≤ 2^(2*widthExp h) * (2^(2*pointsExp h) * (n+1)^2) :=
      Nat.mul_le_mul_left _ (points_sq_two_pow h n)
    _ = 2^(2*widthExp h + 2*pointsExp h) * (n+1)^2 := pow2_2 _ _ _

theorem bound_tablesCost' (h n : ℕ) :
    Layout.tablesCost (Layout.width h n) h ≤ 2^(tablesExp h) * (n+1)^2 := by
  refine (bound_tablesCost (Layout.width h n) h).trans ?_
  calc 2^22*(h*(h+3)+1)^7*(Layout.width h n+2)^2
      ≤ 2^22 * 2^(7*(h*(h+3)+1)) * (2^(2*widthExp h + 2*pointsExp h) * (n+1)^2) :=
      Ctrl.mul3_le le_rfl (le_two_pow (h*(h+3)+1) 7) (width_sq_labels h n)
    _ = 2^22 * (2^(7*(h*(h+3)+1)) * (2^(2*widthExp h + 2*pointsExp h) * (n+1)^2)) := by ring
    _ = 2^(tablesExp h) * (n+1)^2 := by
      rw [tablesExp]
      rw [pow2_2,pow2_2]
      congr 1
      ring

theorem bound_filterCost' (h n : ℕ) :
    Grid.filterCost (2*h+2) (h*(h+3)) (Layout.width h n) (points h n) ≤
      2^(filterExp h) * (n+1)^3 := by
  refine (bound_filterCost (2*h+2) (h*(h+3)) (Layout.width h n) (points h n)).trans ?_
  -- the envelope of one round: the square of the counts, the exponential factor and
  -- the square of the width, each below a power of two
  have hR : roundEnv (2*h+2) (h*(h+3)) (Layout.width h n) ≤
      ((2^(2*(h*(h+3)+1)) * 2^(2*(2*h+2+1))) * 2^(explExp (h*(h+3)+1))) *
        (2^(2*widthExp h + 2*pointsExp h) * (n+1)^2) := by
    unfold roundEnv
    exact Ctrl.mul4_le (le_two_pow (h*(h+3)+1) 2) (le_two_pow (2*h+2+1) 2)
      (expl_le (h*(h+3)+1)) (width_sq_labels h n)
  calc 2^22*(points h n+1)*2^(h*(h+3)+(2*h+2))*roundEnv (2*h+2) (h*(h+3)) (Layout.width h n)
      ≤ 2^22 * (2^(pointsExp h) * (n+1)) * 2^(h*(h+3)+(2*h+2)) *
        (((2^(2*(h*(h+3)+1)) * 2^(2*(2*h+2+1))) * 2^(explExp (h*(h+3)+1))) *
          (2^(2*widthExp h + 2*pointsExp h) * (n+1)^2)) :=
      Ctrl.mul4_le le_rfl (points_two_pow h n) le_rfl hR
    _ = (2^22 * (2^(pointsExp h) * (2^(h*(h+3)+(2*h+2)) * (2^(2*(h*(h+3)+1)) *
        (2^(2*(2*h+2+1)) * (2^(explExp (h*(h+3)+1)) *
          (2^(2*widthExp h + 2*pointsExp h) * ((n+1)*((n+1)*(n+1)))))))))) := by ring
    _ = 2^(filterExp h) * ((n+1)*((n+1)*(n+1))) := by
      rw [filterExp]
      rw [pow2_2,pow2_2,pow2_2,pow2_2,pow2_2,pow2_2]
    _ = _ := by rw [show (n+1)*((n+1)*(n+1)) = (n+1)^3 by ring]

/-- The largest of the exponents of the three parts of the grid stage. -/
def gridExp (h : ℕ) : ℕ :=
  max (sizesExp h) (max (tablesExp h) (filterExp h))

set_option maxHeartbeats 2000000 in
theorem gridExp_le (h : ℕ) : gridExp h + 2 ≤ 2^8*(h+1)^4 := by
  have hA : sizesExp h + 2 ≤ 2^8*(h+1)^4 := by
    unfold sizesExp pointsExp types
    poly_le
  have hB : tablesExp h + 2 ≤ 2^8*(h+1)^4 := by
    unfold tablesExp widthExp pointsExp types
    poly_le
  have hC : filterExp h + 2 ≤ 2^8*(h+1)^4 := by
    unfold filterExp explExp widthExp pointsExp types
    poly_le
  have hM : max (sizesExp h + 2) (max (tablesExp h + 2) (filterExp h + 2)) ≤ 2^8*(h+1)^4 :=
    max_le hA (max_le hB hC)
  unfold gridExp
  omega

set_option maxHeartbeats 2000000 in
/-- The grid stage of a core order of length `h` over `n` labels costs at most a power
of two in a polynomial of `h` times the cube of `n+1`. -/
theorem bound_gridOfCost (h n : ℕ) : Layout.gridOfCost h n ≤ 2^(gridExp h + 2) * (n+1)^3 := by
  have h3 := bound_sizesCost' h n
  have h4 := bound_tablesCost' h n
  have h5 := bound_filterCost' h n
  have hs : sizesExp h ≤ gridExp h := by unfold gridExp; omega
  have ht : tablesExp h ≤ gridExp h := by unfold gridExp; omega
  have hf : filterExp h ≤ gridExp h := by unfold gridExp; omega
  have hsum : ∀ e s t f : ℕ, s ≤ e → t ≤ e → f ≤ e → 2^s + (2^t + 2^f) ≤ 2^(e+2) := by
    intro e s t f hs ht hf
    rw [← Nat.add_assoc]
    exact three_le_two_pow (two_pow_mono hs) (two_pow_mono ht) (two_pow_mono hf)
  have hcub : ∀ X : ℕ, X+1 ≤ (X+1)^3 := by
    intro X
    have h : 1 ≤ (X+1)^2 := Nat.one_le_pow 2 (X+1) (by omega)
    calc X+1 = (X+1)*1 := by ring
      _ ≤ (X+1)*(X+1)^2 := Nat.mul_le_mul_left (X+1) h
      _ = (X+1)^3 := by ring
  have hsq : ∀ X : ℕ, (X+1)^2 ≤ (X+1)^3 :=
    fun X => Nat.pow_le_pow_right (show 0 < X+1 by omega) (show 2 ≤ 3 by omega)
  have hmul : ∀ c a b : ℕ, a ≤ b → c*a ≤ c*b := fun c a b h => Nat.mul_le_mul_left c h
  unfold Layout.gridOfCost Layout.gridMaskCost
  calc Layout.sizesCost h n + (Layout.tablesCost (Layout.width h n) h +
        Grid.filterCost (2*h+2) (h*(h+3)) (Layout.width h n) (points h n))
      ≤ 2^(sizesExp h) * (n+1) + (2^(tablesExp h) * (n+1)^2 + 2^(filterExp h) * (n+1)^3) :=
      Nat.add_le_add h3 (Nat.add_le_add h4 h5)
    _ ≤ 2^(sizesExp h) * (n+1)^3 + (2^(tablesExp h) * (n+1)^3 + 2^(filterExp h) * (n+1)^3) :=
      Nat.add_le_add (hmul _ _ _ (hcub n))
        (Nat.add_le_add (hmul _ _ _ (hsq n)) le_rfl)
    _ = (2^(sizesExp h) + (2^(tablesExp h) + 2^(filterExp h))) * (n+1)^3 := by ring
    _ ≤ 2^(gridExp h + 2) * (n+1)^3 :=
      Nat.mul_le_mul_right _ (hsum (gridExp h) _ _ _ hs ht hf)

/-- The factor of the uniform bound for the grid stage: a power of two in a polynomial
of the cover bound. -/
def gridFactor (k : ℕ) : ℕ := 2^(2^8*(2*k+1)^4)

theorem gridFactor_primitive : Nat.Primrec gridFactor :=
  HasseCounting.power (Nat.Primrec.const 2)
    (HasseCounting.times (Nat.Primrec.const (2^8))
      (HasseCounting.power (HasseCounting.plus (HasseCounting.times (Nat.Primrec.const 2)
        Nat.Primrec.id) (Nat.Primrec.const 1)) (Nat.Primrec.const 4)))

/-- The grid setup, tables and all minor tests in the number of labels. -/
theorem gridOfCost_labels (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    Layout.gridOfCost (Exec.core I).length I.n ≤ gridFactor k * (I.n+1)^3 := by
  have hl : (Exec.core I).length = (chosen I).card := by
    rw [(Exec.core_perm I).length_eq,Finset.length_toList]
  have hh : (Exec.core I).length ≤ 2*k := hl ▸ chosen_le hk
  have h1 : gridExp (Exec.core I).length + 2 ≤ 2^8*((Exec.core I).length+1)^4 := gridExp_le _
  have h2 : 2^8*((Exec.core I).length+1)^4 ≤ 2^8*(2*k+1)^4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
  calc Layout.gridOfCost (Exec.core I).length I.n
      ≤ 2^(gridExp (Exec.core I).length + 2) * (I.n+1)^3 := bound_gridOfCost _ _
    _ ≤ 2^(2^8*(2*k+1)^4) * (I.n+1)^3 :=
      Nat.mul_le_mul_right _ (two_pow_mono (h1.trans h2))
    _ = gridFactor k * (I.n+1)^3 := rfl

/-- For a core of at most `2k` entries, the grid stage costs at most `gridFactor k`
times the cube of the input length and one. -/
theorem gridOfCost_bound (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    Layout.gridOfCost (Exec.core I).length I.n ≤ gridFactor k * ((encodeInput I).length + 1)^3 := by
  have hL : I.n + 1 ≤ (encodeInput I).length + 1 := by
    rw [HasseVertexCoverFPT.input_length]
    omega
  exact (gridOfCost_labels I hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 3))

end GridBound

/-! ### The headline from a points stage -/

section Headline

variable {K : Type} [DecidableEq K]

/-- Two multiples of powers of a number of at least one, below one multiple of the larger
power. -/
theorem two_pow_le {a b X e f E : ℕ} (hX : 1 ≤ X) (he : e ≤ E) (hf : f ≤ E) :
    a*X^e + b*X^f ≤ (a+b)*X^E := by
  have h1 : a*X^e ≤ a*X^E := Nat.mul_le_mul_left a (Nat.pow_le_pow_right hX he)
  have h2 : b*X^f ≤ b*X^E := Nat.mul_le_mul_left b (Nat.pow_le_pow_right hX hf)
  calc a*X^e + b*X^f ≤ a*X^E + b*X^E := Nat.add_le_add h1 h2
    _ = (a+b)*X^E := by ring

/-- The rounds of the interpolation stage of a points stage cost at most
`(gridFactor k + pc k) (L+1)^max 3 pe` when the points stage's rounds cost at most
`pc k (L+1)^pe` and the core has at most `2k` entries. -/
theorem interpCost_bound {cost : Input → ℕ} (I : Input) {k pc pe : ℕ} (hk : hasCoverAtMost I k)
    (h : cost I ≤ pc * ((encodeInput I).length + 1)^pe) :
    Layout.gridOfCost (Exec.core I).length I.n + cost I ≤
      (gridFactor k + pc) * ((encodeInput I).length + 1)^max 3 pe := by
  have hL : 1 ≤ (encodeInput I).length + 1 := by omega
  have h1 := gridOfCost_bound I hk
  have h2 := two_pow_le (a := gridFactor k) (b := pc) (X := (encodeInput I).length + 1)
    (e := 3) (f := pe) (E := max 3 pe) hL (by omega) (by omega)
  exact (Nat.add_le_add h1 h).trans h2

section
variable {r : Loop.Reg → Port K} {ρ : Layout.Reg → Port K} {Wd Out : Port K}
    [Fintype K] (p : PointStage (Port K) r ρ Wd Out interpWidth)
    (u : Arith.Wiring (Port K)) (X W2 N N' One Cn T' T'' : Port K)
    (hnd' : (r .census :: X :: Wd :: W2 :: N :: N' :: One :: Cn :: Out :: T' :: T'' :: u.list).Nodup)
    (hsub' : ∀ A ∈ X :: W2 :: N :: N' :: One :: Cn :: T' :: T'' :: u.list, A ∈ p.scratch)
    (W' Acc T : Port K)
    (hr : Function.Injective r) (hw : r .width = .size) (ht : r .table = .source)
    (hwork : ∀ A ∈ Wd :: Out :: W' :: Acc :: p.scratch, ∃ a, A = Port.work a)
    (hne : ∀ A ∈ Wd :: Out :: W' :: Acc :: p.scratch, ∀ y, r y ≠ A)
    (hnd : (Wd :: W' :: Out :: Acc :: T :: u.list).Nodup)
    (hAs : Acc ∉ Wd :: Out :: p.scratch)
    (hsub : ∀ A ∈ T :: u.list, A ∈ p.scratch)
    (pc : ℕ → ℕ) (pe : ℕ) (hpc : Nat.Primrec pc)
    (hcost : ∀ I k, hasCoverAtMost I k → p.cost I ≤ pc k * ((encodeInput I).length + 1)^pe)
include p u X W2 N N' One Cn T' T'' hnd' hsub' W' Acc T hr hw ht hwork hne hnd hAs hsub pc pe hpc hcost

/-- A points stage whose rounds cost at most `pc k (L+1)^pe` for a primitive-recursive
`pc` gives the headline. Its interpolation stage uses the bit length `interpWidth`, whose
flow costs at most `2^4 (n+1)^2` transitions, and its rounds cost at most
`(gridFactor k + pc k) (L+1)^max 3 pe`. -/
theorem time_of_points : BooleanTime (max 4 pe) := by
  have deg : max 4 pe = max 1 (exponent (max (max (max 3 pe) (max 1 (2*2))) (2+1)) (max 2 2)) := by
    unfold exponent
    omega
  rw [deg]
  obtain ⟨i, e1, e2, e3, e4, e5, e6⟩ :=
    interpOf p hr (interpWidthFlow r ρ Wd) interpWidthCost (interpWidth_runs p)
      interpWidth_pos interpWidth_count
  have hcost' : ∀ I k, hasCoverAtMost I k →
      i.cost I ≤ (fun k => gridFactor k + pc k) k * ((encodeInput I).length + 1)^max 3 pe := by
    intro I k hk
    rw [e6]
    exact interpCost_bound I hk (hcost I k hk)
  refine HasseCounting.Stack.Cons.time_of_interp (K := K) i u X W2 N N' One Cn T' T'' hnd'
    (fun A hA => e4 ▸ hsub' A hA)
    W' Acc T hr hw ht
    (by rw [e4]; exact hwork) (by rw [e4]; exact hne) hnd (by rw [e4]; exact hAs)
    (by rw [e4]; exact hsub) _ (max 3 pe) 2 2 (2^4) 2 ?_ hcost' ?_ ?_
  · exact HasseCounting.plus gridFactor_primitive hpc
  · intro n
    rw [e1]
    exact interpWidth_le n
  · intro n
    rw [e3]
    exact interpWidthCost_le n

theorem headline_of_points : HasseCoverCountingFPT :=
  (time_of_points p u X W2 N N' One Cn T' T'' hnd' hsub' W'
    Acc T hr hw ht hwork hne hnd hAs hsub pc pe hpc hcost).original

end

end Headline

end HasseCounting.Stack.Points
