import MathProofs.DyadicRank.StoredBatchProfile

/-! Collect the surcharge at fixed widths into one term per record
and one additional reverse access. Keep screening outside the factor Q. -/
noncomputable section
namespace DyadicRank.StoredBatch.Packed
open Radix
open StoredJet (Family)
open StoredRam (address)
open Tape.Ram (framePort)
open WordSieve (bits bound)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M Q C R : ℕ} {N : Fin n → List (Fin n)}

def lastAccess (n p b L : ℕ) :=
  access (Batch.bits (space n p b L)) (L+1) (stride b (address n p L))

def perRecord (n p b L : ℕ) :=
  let a := address n p L
  let A := Batch.bits (space n p b L)
  port A (L+1) (stride b a) + framePort b a (Batch.bits (L+1)) + 3*lastAccess n p b L

theorem surcharge_eq (n p b L : ℕ) :
    surcharge n p b L = (L+1)*perRecord n p b L + lastAccess n p b L := by
  dsimp only [surcharge,extra,perRecord,lastAccess]
  ring

def fixedCost (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p L : ℕ) :=
  let b := bits n M p
  base σ o N M p L + requests (bound n M p)*(perRecord n p b L + lastAccess n p b L)

def rate (n M p Q C : ℕ) :=
  slope n M p Q C + requests (bound n M p)*C*perRecord n p (bits n M p) (Q*C)

theorem price_bound (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p C : ℕ) (hQ : n ≤ Q) :
    StoredRam.limit σ o N M p (Q*C) + requests (bound n M p)*surcharge n p (bits n M p) (Q*C) ≤
      fixedCost σ o N M p (Q*C) + Q*rate n M p Q C := by
  refine (Nat.add_le_add_right (additive_bound σ o N M p C hQ) _).trans_eq ?_
  rw [surcharge_eq]
  dsimp only [fixedCost,rate]
  ring

theorem ranked (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    {P : Family n p} (hQ : n ≤ Q) (hP : Ready σ o N M R (Q*C) P)
    (d : Bank) (hd : space n p (bits n M p) (Q*C) ≤ d.size) (old : StoredJet.Bank n M p) :
    let y := profile σ o N M (Q*C) P w d old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ fixedCost σ o N M p (Q*C) + Q*rate n M p Q C := by
  obtain ⟨he,hc⟩ := profile_spec σ o hn w hm hw hP d hd old
  exact ⟨he,hc.trans (price_bound σ o N M p C hQ)⟩

end DyadicRank.StoredBatch.Packed
