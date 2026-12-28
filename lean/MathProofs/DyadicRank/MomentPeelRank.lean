import MathProofs.DyadicRank.MomentIslandRank

/-! On a fixed vertex order every smaller residual is obtained
by deleting rows of the larger one. This comparison works on
every rectangle, even if neither colouring is closed. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentIsland (part)
open Route (Input)
open Sparse (host)
variable {n d H : ℕ} {N : Input n} {f g : Fin n → Bool} {xs : List (Fin n)}

theorem nested (N : Input n) (hfg : ∀ x, f x = true → g x = true) :
    part (part N g true) f true = part N f true := by
  funext x
  by_cases hx : f x = true
  · simp [part,hx,hfg x hx]
  · simp [part,hx]

theorem residual_cut (N : Input n) (hfg : ∀ x, f x = true → g x = true)
    (s t : Finset (Fin n)) :
    (cut (host (part N f true)) s t).rank ≤ (cut (host (part N g true)) s t).rank := by
  rw [← nested N hfg]
  exact MomentIsland.rank_part _ _ _ _ _

theorem residual_rank (hfg : ∀ x, f x = true → g x = true)
    (h : bounded (host (part N g true)) d H xs) :
    bounded (host (part N f true)) d H xs := by
  rw [← nested N hfg]
  exact MomentIsland.bounded_part f true h

end DyadicRank.MomentPeel
