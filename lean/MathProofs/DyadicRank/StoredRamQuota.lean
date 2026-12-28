import MathProofs.DyadicRank.StoredRamAllowance

/-! Factor the complete stated charge for the division-free program
as one rank quota times a function of p and the word widths. -/
noncomputable section
namespace DyadicRank.StoredRam
open MomentLocal (quota)
open Tape.Formula (factor)
open Sieve.Pinned (InitialBank primeWidth wideWidth Rows entry)
open WordSieve (bound)
variable {n p Q M r : ℕ} {N : Fin n → List (Fin n)}

def rate (σ : PrimeTable.Screening) (n M p Q : ℕ) :=
  let L := Q*(3+factor p 2)
  let B := bound n M p
  let b := primeWidth B
  let k := wideWidth B
  let t := Radix.requests B
  let a := address n p L
  let W := width L
  fixed σ b k t a W + (3+factor p 2)*perGate b t a W + (2+p)*perSite b k t a M

theorem rate_bound (σ : PrimeTable.Screening) (n M p : ℕ) (hn : n+1 ≤ Q) :
    directLimit σ n M p (Q*(3+factor p 2)) ≤ Q*rate σ n M p Q := by
  have h (x y z : ℕ) :
      x + Q*(3+factor p 2)*y + (2+p)*n*z ≤ Q*(x + (3+factor p 2)*y + (2+p)*z) := by
    have hx : x ≤ Q*x := Nat.le_mul_of_pos_left _ (by omega)
    have hs := Nat.mul_le_mul_right z (Nat.mul_le_mul_left (2+p) ((Nat.le_succ n).trans hn))
    exact (Nat.add_le_add (Nat.add_le_add_right hx _) hs).trans_eq (by ring)
  exact (affine σ n M p _).trans (h _ _ _)

theorem ranked (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (h : incidences N p < quota n (Arena.entries N) r p)
    (old : InitialBank (bound n M p)) :
    let Q := quota n (Arena.entries N) r p
    let y := direct σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ Q*rate σ n M p Q := by
  have hu : n+1 ≤ quota n (Arena.entries N) r p :=
    (Nat.le_mul_of_pos_right _ (MomentGrid.scale_pos hr hp)).trans (Nat.le_add_left _ _)
  obtain ⟨he,hc⟩ := direct_spec σ o hn w hm hw (budget_le h) old
  exact ⟨he,hc.trans (rate_bound σ n M p hu)⟩

end DyadicRank.StoredRam
