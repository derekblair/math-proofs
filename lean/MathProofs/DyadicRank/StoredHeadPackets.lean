import MathProofs.DyadicRank.StoredHeadCells

/-! At most n columns are active. The addressed reader needs
neither the total number of keys nor a header for any row. -/
noncomputable section
namespace DyadicRank.StoredHead
open Finset
open Arena (Word)
open Batch (bits)
open MomentStream (inputCost)
open StoredPivot (active scanFee)
open StoredStream (sorted packet pending merge_spec width)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [LinearOrder I] [Fintype I] {n A : ℕ}
variable {d : Bank} {c : I → Option (Word A)}

theorem packets (q : ℕ) [Fact q.Prime] (R : I → Finset (Fin n))
    (h : Ready d c (sorted R)) :
    let a := sweep n d n c
    a.1 = ((active R).sort (· ≤ ·)).map (packet R) ∧
      a.2 ≤ scanFee (ZMod q) R * (width n+inputCost A (bits n)) := by
  let js := (active R).sort (· ≤ ·)
  have hl : js.length = (active R).card := length_sort _ _
  have hk : js.length ≤ n := by simpa [hl] using card_le_univ (active R)
  have hm := merge_spec R js (pairwise_sort _ _) (sort_nodup _ _)
    (fun _ hj => by simpa [js] using hj) n hk
  rw [hl,← StoredStream.sorted_eq] at hm
  obtain ⟨he,hc⟩ := sweep_spec n h
  refine ⟨he.trans hm.1,hc.trans ?_⟩
  have hu : (active R).card * (2*Fintype.card I) ≤ scanFee (ZMod q) R := by
    let t := ∑ j ∈ active R, (2*Fintype.card I+Fintype.card I*(StoredPivot.hits R j).card)
    have ht : (active R).card * (2*Fintype.card I) ≤ t := by
      rw [← Nat.nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun _ _ => Nat.le_add_right _ _
    exact (ht.trans (Nat.le_add_left _ (Fintype.card I^2))).trans (Nat.le_add_right _ _)
  rw [hm.1,List.length_map,hl,← Nat.mul_assoc,Nat.mul_add]
  exact Nat.add_le_add (hm.2.trans ((Nat.mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right _ hu))) (Nat.mul_le_mul_right _ (slots_le q R))

end DyadicRank.StoredHead
