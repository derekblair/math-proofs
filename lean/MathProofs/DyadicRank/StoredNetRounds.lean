import MathProofs.DyadicRank.StoredNetFamily
import MathProofs.DyadicRank.StoredBuildVisitRounds

/-! The actual tape length and the cost of preparing its private
suffix are accumulated over the same screened list. -/
noncomputable section
namespace DyadicRank.StoredNet
open Radix
open StoredFast (oddBits odd_fit odd_pos)
open MomentLocal (quota)
open Route (Input)
variable {n p r : ℕ} {N : Input n}

def rounds (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (N : Input n) (p w : ℕ) :=
  let F := generate o N p (oddBits 2 B)
  (σ.run 2 (requests B)).1.attach.map fun q =>
    let z := F ⟨q.val,certified σ 2 B odd_pos q.val q.property⟩
    z.1.code.length*w + z.2

theorem rounds_bound (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (w : ℕ) :
    let Q := quota n (Arena.entries N) r p
    let b := oddBits 2 B
    (rounds σ B o N p w).sum ≤
      requests B * (Q*coefficient n p b*w + relocation n p b Q) := by
  let Q := quota n (Arena.entries N) r p
  let b := oddBits 2 B
  have h : ∀ x ∈ rounds σ B o N p w,
      x ≤ Q*coefficient n p b*w + relocation n p b Q := by
    intro x hx
    unfold rounds at hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    let a : PrimeTape.Entry := ⟨q.val,certified σ 2 B odd_pos q.val q.property⟩
    obtain ⟨hv,ht⟩ := generate_spec o hn hr hp ha a (odd_fit σ 2 B q.val q.property)
      ((StoredFast.odd_screen σ B).2.2.2 q.val q.property)
    exact Nat.add_le_add (Nat.mul_le_mul_right w hv.2.2.1) ht
  refine (List.sum_le_length_nsmul _ _ h).trans_eq ?_
  dsimp only [rounds,Q,b]
  rw [List.length_map,List.length_attach,PrimeTape.Shift.supplied σ 2 B odd_pos,smul_eq_mul]

end DyadicRank.StoredNet
