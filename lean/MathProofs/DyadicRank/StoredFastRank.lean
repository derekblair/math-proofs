import MathProofs.DyadicRank.StoredFastAffine

/-! Apply the quota to all signed outputs together. The host need
only satisfy its stated rank bound. Program selection precedes
the charged execution. Only characteristic two is excluded. -/
noncomputable section
namespace DyadicRank.StoredFast
open MomentLocal (quota quota_base)
open StoredBatch.Packed (space)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open WordSieve (bound)
variable {n p M r : ℕ} {N : Fin n → List (Fin n)}

def oddLength (o : Order (Fin n)) (N : Fin n → List (Fin n)) (M r p : ℕ) :=
  quota n (Arena.entries N) r p * coefficient (depth o) p (oddBits 2 (bound n M p))

theorem ranked (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (d : Bank) (hd : space n p (oddBits 2 (bound n M p))
      (oddLength o N M r p) ≤ d.size)
    (old : OddBank 2 (bound n M p)) :
    let D := 2
    let Q := quota n (Arena.entries N) r p
    let C := coefficient (depth o) p (oddBits D (bound n M p))
    let y := profile σ N M (Q*C) w d old
    y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 ≤ oddFixed σ D n M p (Q*C) + Q*oddRate D n M p Q C := by
  let D := 2
  let Q := quota n (Arena.entries N) r p
  let C := coefficient (depth o) p (oddBits D (bound n M p))
  have hQ : n ≤ Q := (Nat.le_succ n).trans (quota_base n (Arena.entries N) hr hp).1
  obtain ⟨he,hc⟩ := profile_spec (L := Q*C) σ o hn w hm hw hr hp ha le_rfl d hd old
  exact ⟨he,hc.trans (price_bound σ D n M p Q C hQ)⟩

end DyadicRank.StoredFast
