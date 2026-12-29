import Mathlib.Algebra.BigOperators.Ring.List
import MathProofs.DyadicRank.StoredWordFamily
import MathProofs.DyadicRank.StoredNetRounds

/-! The comparison is only on the screened primes, where the
declared residue width suffices. Repeated calls share this work. -/
noncomputable section
namespace DyadicRank.StoredWord
open Radix
open StoredFast (oddBits odd_fit odd_pos)
open Route (Input)
variable {n : ℕ}

def rounds (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (N : Input n) (p w : ℕ) :=
  let F := generate o N p (oddBits 2 B)
  (σ.run 2 (requests B)).1.attach.map fun q =>
    let z := (F ⟨q.val,certified σ 2 B odd_pos q.val q.property⟩).1
    z.1.code.length*w + z.2

theorem rounds_eq (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (N : Input n) (p w : ℕ) :
    rounds σ B o N p w = StoredNet.rounds σ B o N p w := by
  unfold rounds StoredNet.rounds
  apply List.map_congr_left
  intro q _
  let a : PrimeTape.Entry := ⟨q.val,certified σ 2 B odd_pos q.val q.property⟩
  have he := generate_eq o N p a (odd_fit σ 2 B q.val q.property)
  exact congrArg (fun z : StoredJet.Program n p × ℕ => z.1.code.length*w + z.2) he

def columns (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n) (p : ℕ) :=
  let F := build o N p (oddBits 2 B)
  (σ.run 2 (requests B)).1.attach.map fun q =>
    (F ⟨q.val,certified σ 2 B odd_pos q.val q.property⟩).2

theorem columns_le (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (N : Input n) (p : ℕ) :
    (columns σ B o N p).sum ≤ (StoredPivot.rounds σ B o N).sum * rate (oddBits 2 B) := by
  unfold columns StoredPivot.rounds
  rw [← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro q _
  let a : PrimeTape.Entry := ⟨q.val,certified σ 2 B odd_pos q.val q.property⟩
  exact (build_spec o N p a (odd_fit σ 2 B q.val q.property)).2

end DyadicRank.StoredWord
