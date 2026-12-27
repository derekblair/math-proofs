import MathProofs.DyadicRank.Layout
import Mathlib.Data.Fin.Tuple.Basic

/-! Read each kernel as a sum over all assignments to its internal roles.
The tuple domains depend on individual path lengths. -/
noncomputable section
namespace DyadicRank
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem sum_tuples {n : ℕ} {R : Type} [AddCommMonoid R] (F : (Fin (n+1) → V) → R) :
    (∑ f, F f) = ∑ x, ∑ g : Fin n → V, F (Fin.cons x g) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => V)).sum_comp F, Fintype.sum_prod_type]
  rfl

def walk (A : Mat V) : (ws : List (V → ℚ)) → V → V → (Fin ws.length → V) → ℚ
  | [], x, y, _ => A x y
  | w :: ws, x, y, f => A x (f 0) * w (f 0) *
      walk A ws (f 0) y (fun i => f i.succ)

theorem path_literal (A : Mat V) (ws : List (V → ℚ)) (x y : V) :
    path A ws x y = ∑ f, walk A ws x y f := by
  induction ws generalizing x with
  | nil => simp [path, walk]
  | cons w ws ih =>
    rw [path_step]
    refine Eq.trans ?_ (sum_tuples (n := ws.length) (walk A (w :: ws) x y)).symm
    apply sum_congr rfl
    intro z _
    rw [ih, mul_sum]
    simp only [walk, Fin.cons_zero, Fin.cons_succ]

def parallel (o : Order V) (A : Mat V) (u v : V → ℚ) {p : ℕ}
    (ws : Fin p → List (V → ℚ)) : ℚ :=
  dyadic o true (List.ofFn fun i => path A (ws i)) u v

/-- No restrictions on endpoint or internal collisions. The case p=3 gives
weighted theta homomorphisms. -/
theorem parallel_literal (o : Order V) (A : Mat V) (u v : V → ℚ) {p : ℕ}
    (ws : Fin p → List (V → ℚ)) :
    parallel o A u v ws =
    ∑ x, ∑ y, u x * v y *
      ∑ f : (i : Fin p) → Fin (ws i).length → V, ∏ i, walk A (ws i) x y (f i) := by
  rw [parallel, dyadic_eq]
  simp only [true_or, ite_true, entries, List.map_ofFn, Function.comp_apply,
    Fin.prod_ofFn, path_literal, Fintype.prod_sum]

/-- Zero and one adjacency entries from raw neighbor sets. -/
def adj (N : V → Finset V) : Mat V := Matrix.of fun x y => if y ∈ N x then 1 else 0

end DyadicRank
