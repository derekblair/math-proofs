import MathProofs.DyadicRank.StoredJetRecovery

/-! An unconditional witness for the tape interface, with its own
length. A compiler can replace it without changing the CRT proof. -/
noncomputable section
namespace DyadicRank.StoredJet
open Sieve.Pinned (Rows entry circuit)
variable {n p M : ℕ} {N : Fin n → List (Fin n)}

theorem reference_ready (σ : PrimeTable.Screening) (o : Order (Fin n))
    (hn : ∀ x, x ∉ N x) (M R p : ℕ) :
    Ready σ o N M R (circuit N p).size (fun _ => reference N p) := by
  intro q hq
  letI : Fact q.val.Prime := ⟨q.property⟩
  have hg := (screen_spec σ o N M p).2.2.2 q.val hq
  exact ⟨reference_ok hn hg R p,(reference_length N p).le⟩

theorem reference_profile (σ : PrimeTable.Screening) (o : Order (Fin n))
    (hn : ∀ x, x ∉ N x) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (old : Bank n M p) :
    let y := profile σ o N M (fun _ => reference N p) w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ limit σ o N M p (circuit N p).size :=
  profile_spec σ o hn w hm hw (reference_ready σ o hn M 0 p) old

end DyadicRank.StoredJet
