import MathProofs.DyadicRank.StoredWordWalk

/-! The two scans of each head and the increments together still fit
one identifier width per old logical unit. Each active column has a
source row, so d times its hit count covers all its increments. -/
noncomputable section
namespace DyadicRank.StoredStream
open Finset
open StoredPivot (active hits scanFee)
variable {I : Type} [LinearOrder I] [Fintype I] {n : ℕ}

theorem indexed_le (q : ℕ) [Fact q.Prime] (R : I → Finset (Fin n)) :
    (indexed (sorted R)).2 ≤ scanFee (ZMod q) R * width n := by
  let d := Fintype.card I
  let js := (active R).sort (· ≤ ·)
  have he : js.toFinset = active R := by ext; simp [js]
  have hi : ((stream (sorted R)).1.map increments).sum =
      (∑ j ∈ active R, (hits R j).card) * width n := by
    rw [(stream_spec R).1,List.map_map,
      ← List.sum_toFinset _ (show js.Nodup from sort_nodup _ _),he,sum_mul]
    rfl
  have hm : (active R).card * (2*d) + (∑ j ∈ active R, (hits R j).card) ≤
      ∑ j ∈ active R, (2*d+d*(hits R j).card) := by
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul]
    refine Nat.add_le_add_left (sum_le_sum ?_) _
    intro j hj
    obtain ⟨i,_,_⟩ := mem_biUnion.mp hj
    have hd : 1 ≤ d := Fintype.card_pos_iff.mpr ⟨i⟩
    simpa only [one_mul] using Nat.mul_le_mul_right (hits R j).card hd
  simp only [indexed_eq,hi]
  refine (Nat.add_le_add_right (stream_spec R).2 _).trans ?_
  rw [← mul_assoc,← add_mul]
  exact Nat.mul_le_mul_right _ ((hm.trans (Nat.le_add_left _ (d^2))).trans (Nat.le_add_right _ _))

end DyadicRank.StoredStream
