import MathProofs.DyadicRank.StoredChainLaw
import MathProofs.DyadicRank.StoredOrderGap

/-! The same implication holds after relabeling and repeating arcs. -/
namespace DyadicRank.StoredChain
open StoredOrder
variable {n : ℕ} {N : Route.Input n}

theorem ordered {α : Type} [LinearOrder α] (f : Fin n → α) (hf : Function.Injective f)
    (he : ∀ x y, y ∈ N x ↔ f x < f y) : Law N := by
  refine ⟨fun x hx => (lt_irrefl _) ((he x x).mp hx),?_,?_⟩
  · intro x a y ha hy
    exact (he x y).mpr (lt_trans ((he x a).mp ha) ((he a y).mp hy))
  · intro x a y _ _ hn
    rw [he,he]
    exact lt_or_gt_of_ne (fun e => hn (hf e))

theorem tournament_law (n : ℕ) : Law (tournament n) :=
  ordered id Function.injective_id arc

end DyadicRank.StoredChain
