import HasseStage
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

/-- A multiple of a power is below the power of two of its exponent and binary length. -/
theorem mul_le_two_pow {x a c e : ℕ} (hc : c ≤ 2^e) : c*x^a ≤ 2^(e+a*x) :=
  calc c*x^a ≤ 2^e*2^(a*x) := Nat.mul_le_mul hc (le_two_pow x a)
    _ = 2^(e+a*x) := (pow_add 2 e (a*x)).symm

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
  unfold Layout.pointsCost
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
        Layout.widthCost (types h) (2*h+2) (points h n)) := by unfold Layout.sizesCost; ring
    _ ≤ 2^7*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1)))) +
        (2^12*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1)))) +
        2^5*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1))))) :=
      Nat.add_le_add hr (Nat.add_le_add h3' h4')
    _ ≤ 2^13*((types h+1)^2*((2*h+2+1)^2*((2^(2*h+2+types h)+1)*(points h n+1)))) := hs
    _ = 2^13*(types h+1)^2*(2*h+2+1)^2*(2^(2*h+2+types h)+1)*(points h n+1) := by ring

end Bounds

end HasseCounting.Stack.Points
