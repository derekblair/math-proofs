import MathProofs.DyadicRank.StoredBuildDeliveryCount

/-! Probe and field-operation fees are distinct from output gate
counts. Neither charges an implementation of the generator's memory
or control. The unit prices in the last bound are free parameters. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Radix (requests)
open StoredFast (oddBits)
open MomentLocal (quota)
variable {n p ρ B Q C : ℕ} {N : Route.Input n}
  {σ : PrimeTable.Screening} {o : Order (Fin n)}

def Scheduled (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (N : Route.Input n) (p ρ : ℕ) : Prop :=
  (StoredPivot.rounds σ B o N).sum ≤ quota n (Arena.entries N) ρ p * (requests B * StoredPivot.rate (depth o)) ∧
  (emissions σ B (family o N p ρ (oddBits 2 B))).sum ≤
    requests B * limit n (Arena.entries N) (depth o) p ρ (oddBits 2 B)

theorem scheduled (σ : PrimeTable.Screening) (B : ℕ)
    (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ ρ) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) ρ (depth o) o.vertices) :
    Scheduled σ B o N p ρ :=
  ⟨StoredPivot.rounds_bound σ B o N hr hp ha,emissions_bound σ B o hn hr hp ha⟩

theorem Scheduled.affine (h : Scheduled σ B o N p ρ)
    (hq : quota n (Arena.entries N) ρ p ≤ Q)
    (hl : limit n (Arena.entries N) (depth o) p ρ (oddBits 2 B) ≤ Q*C) (u v : ℕ) :
    rescan p (StoredPivot.rounds σ B o N)*u +
      (emissions σ B (family o N p ρ (oddBits 2 B))).sum*v ≤
      Q * (requests B * (p.factorial * StoredPivot.rate (depth o) * u + C*v)) := by
  have hx := h.1.trans (Nat.mul_le_mul_right _ hq)
  have hy := h.2.trans (Nat.mul_le_mul_left _ hl)
  rw [rescan_eq]
  refine (Nat.add_le_add (Nat.mul_le_mul_right u (Nat.mul_le_mul_left p.factorial hx))
    (Nat.mul_le_mul_right v hy)).trans_eq ?_
  ring

end DyadicRank.StoredBuild
