import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-! Reverse differentiation for division-free straight-line programs. An
instruction overwrites a register. The two source registers can alias one
another or the destination. The reverse pass uses the old forward state. -/
namespace DyadicRank.Tape
open Finset TrivSqZeroExt

inductive Gate (I : Type) where
  | const (z : ℤ)
  | add (a b : I)
  | mul (a b : I)

abbrev Code (I : Type) := List (I × Gate I)
variable {I R : Type} [DecidableEq I] [CommRing R]

def eval (g : Gate I) (x : I → R) : R :=
  match g with
  | .const z => z
  | .add a b => x a + x b
  | .mul a b => x a * x b

def run : Code I → (I → R) → I → R
  | [], x => x
  | (j,g) :: ps, x => run ps (Function.update x j (eval g x))

def bump (u : I → R) (a : I) (w : R) := Function.update u a (u a + w)

/-- Costs count scalar ring additions and multiplications, including
the forward operation. Assignments and register access are separate. -/
def pull (g : Gate I) (x u : I → R) (j : I) : (I → R) × ℕ :=
  let du := Function.update u j 0
  match g with
  | .const _ => (du, 0)
  | .add a b => (bump (bump du a (u j)) b (u j), 3)
  | .mul a b => (bump (bump du a (x b * u j)) b (x a * u j), 5)

def sweep (r : I) : Code I → (I → R) → (I → R) × ℕ
  | [], _ => (fun i => if i = r then 1 else 0, 0)
  | (j,g) :: ps, x =>
    let next := sweep r ps (Function.update x j (eval g x))
    let here := pull g x next.1 j
    (here.1, next.2 + here.2)

theorem sweep_cost (r : I) (ps : Code I) (x : I → R) :
    (sweep r ps x).2 ≤ 5 * ps.length := by
  induction ps generalizing x with
  | nil => simp [sweep]
  | cons c ps ih =>
    obtain ⟨j,g⟩ := c
    have h := ih (Function.update x j (eval g x))
    have hc : ∀ u, (pull g x u j).2 ≤ 5 := by
      intro u
      cases g <;> simp [pull]
    simp only [sweep, List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add h (hc _)

def jet (x v : I → R) (i : I) : DualNumber R := (x i, v i)

def tangent (g : Gate I) (x v : I → R) : R :=
  match g with
  | .const _ => 0
  | .add a b => v a + v b
  | .mul a b => x a * v b + v a * x b

private theorem update_jet (g : Gate I) (x v : I → R) (j : I) :
    Function.update (jet x v) j (eval g (jet x v)) =
      jet (Function.update x j (eval g x)) (Function.update v j (tangent g x v)) := by
  funext i
  by_cases hi : i = j
  · subst i
    rw [Function.update_self]
    apply TrivSqZeroExt.ext
    · change (eval g (jet x v)).fst = Function.update x j (eval g x) j
      rw [Function.update_self]
      cases g <;> simp only [eval, fst_intCast, fst_add, fst_mul] <;> rfl
    · change (eval g (jet x v)).snd = Function.update v j (tangent g x v) j
      rw [Function.update_self]
      cases g <;> simp only [eval, tangent, snd_intCast, snd_add, DualNumber.snd_mul] <;> rfl
  · rw [Function.update_of_ne hi]
    change (x i, v i) = (Function.update x j (eval g x) i, Function.update v j (tangent g x v) i)
    rw [Function.update_of_ne hi, Function.update_of_ne hi]

variable [Fintype I]

def dot (v u : I → R) : R := ∑ i, v i * u i

private theorem dot_bump (v u : I → R) (a : I) (w : R) :
    dot v (bump u a w) = dot v u + v a * w := by
  have h (i : I) : v i * bump u a w i = v i * u i + if i = a then v i * w else 0 := by
    by_cases hi : i = a
    · subst i
      simp [bump, mul_add]
    · simp [bump, hi]
  simp only [dot, h, sum_add_distrib, Fintype.sum_ite_eq']

private theorem dot_write (v u : I → R) (a : I) (w : R) :
    dot (Function.update v a w) u = dot v (Function.update u a 0) + w * u a := by
  have h (i : I) : Function.update v a w i * u i =
      v i * Function.update u a 0 i + if i = a then w * u i else 0 := by
    by_cases hi : i = a
    · subst i
      simp
    · simp [hi]
  simp only [dot, h, sum_add_distrib, Fintype.sum_ite_eq']

private theorem transpose_step (g : Gate I) (x u v : I → R) (j : I) :
    dot v (pull g x u j).1 = dot (Function.update v j (tangent g x v)) u := by
  rw [dot_write]
  cases g <;> simp only [pull, tangent, dot_bump] <;> ring

/-- One pass computes the linear functional for all directions. -/
theorem sweep_correct (r : I) (ps : Code I) (x v : I → R) :
    dot v (sweep r ps x).1 = (run ps (jet x v) r).snd := by
  induction ps generalizing x v with
  | nil =>
    simp only [sweep, dot, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', run]
    rfl
  | cons c ps ih =>
    obtain ⟨j,g⟩ := c
    simp only [sweep, run, update_jet, transpose_step, ih]

def mark (x : I → R) (i j : I) := if j = i then x j else 0

theorem profile_entry (r : I) (ps : Code I) (x : I → R) (i : I) :
    x i * (sweep r ps x).1 i = (run ps (jet x (mark x i)) r).snd := by
  rw [← sweep_correct]
  simp [dot, mark, ite_mul]

end DyadicRank.Tape
