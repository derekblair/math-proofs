import MathProofs.DyadicRank.StoredHitPrimes
import MathProofs.DyadicRank.StoredFastScreen

/-! Specialize to exactly the screened prime list used by the signed
caller. The prime generator and the later instructions are separate. -/
noncomputable section
namespace DyadicRank.StoredHit
open Radix
open StoredFast (oddBits odd_pos odd_fit)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n c k r p : ℕ} {m s : Bank}

def moduli (σ : PrimeTable.Screening) (B : ℕ) : List (Prime (oddBits 2 B)) :=
  (σ.run 2 (requests B)).1.attach.map fun q : {q // q ∈ (σ.run 2 (requests B)).1} =>
    ⟨q.val,certified σ 2 B odd_pos q.val q.property,odd_fit σ 2 B q.val q.property⟩

theorem moduli_eq (σ : PrimeTable.Screening) (B : ℕ) :
    (moduli σ B).map Subtype.val = (σ.run 2 (requests B)).1 := by
  simp [moduli,List.map_map,Function.comp_def]

theorem screened (σ : PrimeTable.Screening) (B : ℕ)
    (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hk : bounded (Sparse.host N) r (depth o) o.vertices)
    (hm : c+2*r*(2*r*oddBits 2 B) ≤ m.size)
    (hs : k+2*r*width (oddBits 2 B) c k (2*r) ≤ s.size) :
    let b := oddBits 2 B
    let A := width b c k (2*r)
    let z := many c k r o N (moduli σ B) m s
    z.1 = (moduli σ B).map (expected o N) ∧
      Window c (c+2*r*(2*r*b)) m z.2.1 ∧ Window k (k+2*r*A) s z.2.2.1 ∧
      z.2.2.2 ≤ requests B * (MomentLocal.quota n (Arena.entries N) r p *
        StoredPivot.rate (depth o) * rate A b) := by
  have hl := congrArg List.length (moduli_eq σ B)
  rw [List.length_map,PrimeTape.Shift.supplied σ 2 B odd_pos] at hl
  have h := many_spec o N hr hp hk (moduli σ B) hm hs
  dsimp only at h
  rw [hl] at h
  exact h

end DyadicRank.StoredHit
