import MathProofs.DyadicRank.StoredPivotQuota
import MathProofs.DyadicRank.StoredFastScreen

/-! Sum over the actual list used for the signed reconstruction.
Prime generation is separate, and each prime can lose different
pivots. There is no cross-characteristic rank promise. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Radix
open MomentLocal (quota)
variable {n r p : ℕ}

def rounds (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Fin n → List (Fin n)) :=
  (σ.run 2 (requests B)).1.attach.map fun q : {q // q ∈ (σ.run 2 (requests B)).1} =>
    letI : Fact q.val.Prime := ⟨certified σ 2 B StoredFast.odd_pos q.val q.property⟩
    fees q.val N (depth o) o.vertices

theorem rounds_bound (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (N : Fin n → List (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hk : bounded (Sparse.host N) r (depth o) o.vertices) :
    (rounds σ B o N).sum ≤ quota n (Arena.entries N) r p * (requests B * rate (depth o)) := by
  have h : ∀ x ∈ rounds σ B o N, x ≤ quota n (Arena.entries N) r p * rate (depth o) := by
    intro x hx
    unfold rounds at hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    let : Fact q.val.Prime := ⟨certified σ 2 B StoredFast.odd_pos q.val q.property⟩
    exact quota_bound (q := q.val) o N hr hp hk
  refine (List.sum_le_length_nsmul _ _ h).trans_eq ?_
  rw [rounds,List.length_map,List.length_attach,PrimeTape.Shift.supplied σ 2 B StoredFast.odd_pos,
    smul_eq_mul]
  ring

end DyadicRank.StoredPivot
