import Mathlib.Data.Fintype.Card

/-!
# Source graphs and balanced proper colorings

The source graph of the reduction is given by edge ends `left right : E → V`; `EdgeAdj` is its
adjacency. A map `k : V → Fin r` is *balanced* when every color class has exactly `s` vertices,
and *proper* when the two ends of every edge get different colors. With `|V| = r s`, a balanced
proper coloring is an equitable proper `r`-coloring.
-/

universe u v

namespace HasseTreedepth

open Finset

/-- The source graph: `v` and `w` are the ends of an edge. -/
def EdgeAdj {V : Type u} {E : Type v} (left right : E → V) (v w : V) : Prop :=
  ∃ e, (left e = v ∧ right e = w) ∨ (left e = w ∧ right e = v)

variable {V : Type u} {E : Type v} [Fintype V] {r : ℕ}

/-- Every color class has exactly `s` vertices. -/
def Balanced (s : ℕ) (k : V → Fin r) : Prop :=
  ∀ j, (univ.filter (fun w => k w = j)).card = s

/-- The two ends of every edge get different colors. -/
def Proper (left right : E → V) (k : V → Fin r) : Prop :=
  ∀ e, k (left e) ≠ k (right e)

instance {s : ℕ} {k : V → Fin r} : Decidable (Balanced s k) :=
  inferInstanceAs (Decidable (∀ j, (univ.filter (fun w => k w = j)).card = s))

instance [Fintype E] {left right : E → V} {k : V → Fin r} : Decidable (Proper left right k) :=
  inferInstanceAs (Decidable (∀ e, k (left e) ≠ k (right e)))

end HasseTreedepth
