import MathProofs.DyadicRank.StoredDagIntersections

/-! Use the shared code at each screened prime. The proof of the
profile works for every loopless list input, even if sharing is rare. -/
noncomputable section
namespace DyadicRank.StoredDag
open StoredJet (Family Site Implements Ready profile limit Bank profile_spec screen_spec)
open Sieve.Pinned (Rows entry circuit value_circuit)
variable {n p q M L : ℕ} {N : Fin n → List (Fin n)} {o : Order (Fin n)}

theorem implements [Fact q.Prime] (hn : ∀ x, x ∉ N x)
    (hg : q.Coprime (StoredJet.divisor o N)) (R p : ℕ) :
    Implements q o N R (program (circuit N p)) := by
  intro v
  rw [program_eq,StoredJet.contract_eq q o N hn hg,value_circuit]

def family (N : Fin n → List (Fin n)) (p : ℕ) : Family n p := fun _ => program (circuit N p)

theorem ready (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M R p : ℕ) (hl : budget N p ≤ L) : Ready σ o N M R L (family N p) := by
  intro q hq
  letI : Fact q.val.Prime := ⟨q.property⟩
  have hg := (screen_spec σ o N M p).2.2.2 q.val hq
  exact ⟨implements (o := o) hn hg R p,(length_le N p).trans hl⟩

theorem all_sites (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j)) (old : Bank n M p) :
    let y := profile σ o N M (family N p) w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ limit σ o N M p (budget N p) :=
  profile_spec σ o hn w hm hw (ready σ o hn M 0 p le_rfl) old

end DyadicRank.StoredDag
