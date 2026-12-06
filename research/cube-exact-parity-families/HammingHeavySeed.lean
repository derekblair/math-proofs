import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Ring

namespace HammingHeavySeed

variable {X : Type} (A : (X → ℤ) →+ (X → ℤ))
  (η g : X → ℤ) (R : ℤ)

/-- The signed operator of the extra first coordinate, in its two-layer form. -/
def liftOp (u v : X → ℤ) : (X → ℤ) × (X → ℤ) :=
  (fun i => A u i + (R - 1) * v i, fun i => (R - 1) * u i - A v i)

/-- The symbolic heavy-coordinate calculation. The two hypotheses on A
are the neighbor identity and the signed squared-adjacency identity;
a perfect code supplies the Boolean form of the two layers separately. -/
theorem eigenPair (h1 : A η = g) (h2 : A g = fun i => (2*R-1) * η i) :
    liftOp A R (g+η) (g-η) =
      ((fun i => R * (g+η) i), (fun i => R * (g-η) i)) := by
  apply Prod.ext
  · funext i
    simp only [liftOp, map_add, h1, h2, Pi.add_apply, Pi.sub_apply]
    ring
  · funext i
    simp only [liftOp, map_sub, h1, h2, Pi.add_apply, Pi.sub_apply]
    ring

/-- Exact square-change identity after an allowed ±1 weight perturbation. -/
theorem perturbedNorm (r d w ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    r^2 - (d*w)^2 + (d*w+ε)^2 = r^2 + 1 + ε*(2*d*w) := by
  rcases hε with h|h <;> rw [h] <;> ring

#print axioms eigenPair
#print axioms perturbedNorm
end HammingHeavySeed
