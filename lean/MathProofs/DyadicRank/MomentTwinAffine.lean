import MathProofs.DyadicRank.MomentTwinMixedRank

/-! Evaluate the same budget at zero and at the two unit inputs.
Only the counts vary. In particular the digit parameters of these
three evaluations belong to the original instance. -/
noncomputable section
namespace DyadicRank.MomentTwin
open MomentPrune (buildPrice scanPrice)
open MomentTail (basePrice base_rows)
open MomentWidth (survey dense)
open Sieve.Pinned (cells depthLimit)

def AffineCounts (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ n e, f n e + (n+e)*f 0 0 = f 0 0 + n*f 1 0 + e*f 0 1

theorem AffineCounts.add {f g : ℕ → ℕ → ℕ} (hf : AffineCounts f) (hg : AffineCounts g) :
    AffineCounts (fun n e => f n e + g n e) := by
  intro n e
  have h := congrArg₂ (fun x y : ℕ => x + y) (hf n e) (hg n e)
  simp only [Nat.mul_add]
  omega

theorem AffineCounts.bound {f : ℕ → ℕ → ℕ} (hf : AffineCounts f) (n e : ℕ) :
    f n e ≤ e*(f 0 1-f 0 0) + n*(f 1 0-f 0 0) + f 0 0 := by
  have hn := Nat.mul_le_mul_left n (show f 1 0 ≤ f 0 0 + (f 1 0-f 0 0) by omega)
  have he := Nat.mul_le_mul_left e (show f 0 1 ≤ f 0 0 + (f 0 1-f 0 0) by omega)
  have h := hf n e
  rw [Nat.mul_add] at hn he
  rw [Nat.add_mul] at h
  omega

set_option maxHeartbeats 1000000 in
theorem scan_affine (h u p : ℕ) :
    AffineCounts (fun n e => buildPrice n e h u p + selectPrice n e h) := by
  intro n e
  dsimp only [buildPrice,selectPrice,survey,scanPrice]
  ring

set_option maxHeartbeats 1000000 in
theorem recovery_affine (h u p : ℕ) :
    AffineCounts (fun n e => basePrice n e h u p + fixed n h u p) := by
  intro n e
  simp only [base_rows]
  dsimp only [fixed,loadPrice,filePrice,depthLimit,cells,dense]
  ring

end DyadicRank.MomentTwin
