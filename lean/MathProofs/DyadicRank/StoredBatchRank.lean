import MathProofs.DyadicRank.StoredBatchRecovery
import MathProofs.DyadicRank.StoredBatchAffine

/-! A length bound Q*C suffices for any family meeting Ready.
The additive form charges the actual screening term exactly once.
The weaker multiplicative form also absorbs it when Q is positive. -/
noncomputable section
namespace DyadicRank.StoredBatch
open Radix
open StoredJet (Bank Family divisor)
open StoredRam (address width perGate perSite)
open WordSieve (bits wide bound)
open Sieve.Pinned (Rows entry)
variable {n p M R Q C : ℕ} {N : Fin n → List (Fin n)}

def base (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p L : ℕ) :=
  fixed σ (divisor o N) (bits n M p) (wide n M p) (requests (bound n M p))
    (address n p L) (width L)

def slope (n M p Q C : ℕ) :=
  let b := bits n M p
  let k := wide n M p
  let t := requests (bound n M p)
  let a := address n p (Q*C)
  C*perGate b t a (width (Q*C)) + (2+p)*perSite b k t a M

def rate (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p Q C : ℕ) := base σ o N M p (Q*C) + slope n M p Q C

theorem additive_bound (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p C : ℕ) (hQ : n ≤ Q) :
    StoredRam.limit σ o N M p (Q*C) ≤ base σ o N M p (Q*C) + Q*slope n M p Q C := by
  have h (x y z : ℕ) :
      x + Q*C*y + (2+p)*n*z ≤ x + Q*(C*y + (2+p)*z) := by
    have hs := Nat.mul_le_mul_right z (Nat.mul_le_mul_left (2+p) hQ)
    exact (Nat.add_le_add_left hs (x + Q*C*y)).trans_eq (by ring)
  exact (affine σ o N M p _).trans (h _ _ _)

theorem rate_bound (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p C : ℕ) (hQ : n+1 ≤ Q) :
    StoredRam.limit σ o N M p (Q*C) ≤ Q*rate σ o N M p Q C := by
  rw [rate,Nat.mul_add]
  exact (additive_bound σ o N M p C ((Nat.le_succ n).trans hQ)).trans
    (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega : 0 < Q)) _)

theorem ranked_add (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    {P : Family n p} (hQ : n ≤ Q) (hP : Ready σ o N M R (Q*C) P) (old : Bank n M p) :
    let y := profile σ o N M P w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ base σ o N M p (Q*C) + Q*slope n M p Q C := by
  obtain ⟨he,hc⟩ := profile_spec σ o hn w hm hw hP old
  exact ⟨he,hc.trans (additive_bound σ o N M p C hQ)⟩

theorem ranked (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    {P : Family n p} (hQ : n+1 ≤ Q) (hP : Ready σ o N M R (Q*C) P) (old : Bank n M p) :
    let y := profile σ o N M P w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ Q*rate σ o N M p Q C := by
  obtain ⟨he,hc⟩ := profile_spec σ o hn w hm hw hP old
  exact ⟨he,hc.trans (rate_bound σ o N M p C hQ)⟩

end DyadicRank.StoredBatch
