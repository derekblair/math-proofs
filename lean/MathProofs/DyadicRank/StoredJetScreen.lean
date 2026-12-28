import MathProofs.DyadicRank.StoredJetWords

/-! A single set of screened primes for the complete profile. The
denominator comes from the host alone. The profile radius does not
depend on the sizes of intermediate products of merged rows. -/
noncomputable section
namespace DyadicRank.StoredJet
open Sparse (common common_pos)
open Radix (requests)
open WordSieve (bits wide bound)
variable {n : ℕ}

def divisor (o : Order (Fin n)) (N : Fin n → List (Fin n)) :=
  common N (depth o) o.vertices

theorem screen_eq (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p : ℕ) :
    (σ.run (divisor o N) (requests (bound n M p))).1 =
      WordSieve.primesFor (Arena.build o N) o M p := by
  rw [(σ.spec _ _).1,WordSieve.primesFor,Arena.avoid,
    Arena.exclusions_eq _ _ _ (Arena.ready o N).tree,max_eq_right (common_pos _ _ _)] <;> rfl

theorem screen_fit (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p : ℕ) :
    ∀ q ∈ (σ.run (divisor o N) (requests (bound n M p))).1, q ≤ 2^bits n M p := by
  rw [screen_eq]
  intro q hq
  exact (Nat.le_pow_clog (by decide : 1 < 2) q).trans
    (Nat.pow_le_pow_right (by decide) (WordSieve.bits_le (Arena.ready o N) M p q hq))

theorem screen_spec (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p : ℕ) :
    let D := divisor o N
    let B := bound n M p
    let qs := (σ.run D (requests B)).1
    qs.Pairwise Nat.Coprime ∧ 2*B < qs.prod ∧ qs.prod < 2^wide n M p ∧
      ∀ q ∈ qs, q.Coprime D := by
  have h := moduli_spec (divisor o N) (bound n M p) (common_pos _ _ _)
  have ht := WordSieve.fits (Arena.ready o N) M p
  rw [← screen_eq σ o N M p] at ht
  dsimp only
  refine ⟨?_,?_,ht,?_⟩
  · rw [(σ.spec _ _).1]; exact h.2.1
  · rw [(σ.spec _ _).1]; exact h.2.2.2
  · rw [(σ.spec _ _).1]; exact fun q hq => (h.2.2.1 q hq).2

end DyadicRank.StoredJet
