import MathProofs.DyadicRank.LateCRT

/-! The leaf prices of the field sieve all use the same list of primes.
Keep abstract contraction prices separate from bit-column charges. -/
noncomputable section
namespace DyadicRank.WordSieve
open Sieve Sparse
variable {n : ℕ}

def leafPrice (a : Arena.Image n) (o : Order (Fin n)) (N : Route.Input n)
    (R M p : ℕ) (ω : ℝ) (zs : List (Weight (Fin n))) :=
  ((primesFor a o M p).map (Hier.price o N (paths zs) R ω)).sum

theorem leaves_le (a : Arena.Image n) (o : Order (Fin n)) (N : Route.Input n)
    (r M : ℕ) (ω : ℝ) {p : ℕ} (w : Fin p → Weight (Fin n)) (hr : 1 ≤ r) (hω : 2 ≤ ω)
    (h : bounded (host N) r (depth o) o.vertices) :
    let R := Hier.width (depth o) r p
    visit (· + ·) p w (leafPrice a o N R M p ω) ≤
      (p.factorial:ℝ) * limitCost o N p r R M ω := by
  refine visit_le _ _ _ _ (fun zs hz => price_list_le o N p r M ω hr hω h zs hz
    (primesFor a o M p) ?_)
  rw [Fintype.card_fin]
  exact length_le _ _ _ _

end DyadicRank.WordSieve
