import MathProofs.DyadicRank.MomentPeelMin

/-! Removing any eligible subfamily first gives exactly the same
final residual, as lists. In particular a second application
cannot extract even a single additional occurrence. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentIsland (Closed part)
open MomentTwin (Undirected)
open Route (Input)
variable {n : ℕ} {N : Input n} {f : Fin n → Bool} {x : Fin n}

theorem uniform_part (hc : Closed N f) (hx : f x = true) :
    Uniform (part N f true) x ↔ Uniform N x := by
  have hr (a : Fin n) (ha : a ∈ N x) : part N f true a = N a := by
    rw [part,ite_eq_left ((hc x a ha).symm.trans hx)]
  have he : part N f true x = N x := by rw [part,ite_eq_left hx]
  unfold Uniform
  rw [he]
  constructor
  · intro h y hy z hz
    simpa only [hr y hy,hr z hz] using h y hy z hz
  · intro h y hy z hz
    rw [hr y hy,hr z hz]
    exact h y hy z hz

theorem retained (hc : Closed N f) (hx : f x = true) :
    colour (part N f true) x = false ↔ colour N x = false := by
  have he : part N f true x = N x := by rw [part,ite_eq_left hx]
  rw [peel_iff,peel_iff,uniform_part hc hx,he]
  exact and_congr_right fun _ => forall_congr' fun y =>
    forall_congr' fun hy => uniform_part hc ((hc x y hy).symm.trans hx)

theorem same_colour (hu : Undirected N) (hf : Eligible N f) :
    colour (part N f true) = colour N := by
  funext x
  cases hx : f x with
  | false =>
    rw [maximum hu hf hx,peel_iff]
    have he : part N f true x = [] := by simp [part,hx]
    simp [Uniform,he]
  | true =>
    have h := retained hf.1 hx
    revert h
    cases colour (part N f true) x <;> cases colour N x <;> simp

theorem same_residual (hu : Undirected N) (hf : Eligible N f) :
    side (part N f true) true = side N true := by
  unfold side
  rw [same_colour hu hf]
  exact nested N (residual hu hf)

end DyadicRank.MomentPeel
