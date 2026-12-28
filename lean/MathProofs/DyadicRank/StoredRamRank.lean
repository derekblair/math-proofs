import MathProofs.DyadicRank.StoredRamBound

/-! Bounds for the shared register execution, screening and signed
reconstruction. The local condition is sufficient, not necessary.
Neither bound accounts for generating or interning the syntax. -/
noncomputable section
namespace DyadicRank.StoredRam
open StoredJet (Bank)
open Sieve.Pinned (Rows entry)
open WordSieve (bits)
variable {n p M L r : ℕ} {N : Fin n → List (Fin n)}

def limit (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p L : ℕ) :=
  let b := bits n M p
  budget σ o N M p (common n p b L) (each n p b L)

theorem bounded_profile (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (hl : StoredDag.budget N p ≤ L) (old : Bank n M p) :
    let y := profile σ o N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ limit σ o N M p L := by
  obtain ⟨he,hc⟩ := profile_spec σ o hn w hm hw old
  obtain ⟨ha,hb⟩ := ports (bits n M p) hl
  refine ⟨he,hc.trans ?_⟩
  dsimp only [limit,budget,Radix.Joint.limit]
  gcongr

theorem local_profile (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (h : ∀ x, StoredDag.pairs N p x + StoredDag.load N p x ≤ MomentGrid.rankScale r p)
    (old : Bank n M p) :
    let y := profile σ o N M w old
    let Q := MomentLocal.quota n (Arena.entries N) r p
    y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 ≤ limit σ o N M p (Q * (3 + Tape.Formula.factor p 2)) :=
  bounded_profile σ o hn w hm hw (StoredDag.local_budget hr hp h) old

end DyadicRank.StoredRam
