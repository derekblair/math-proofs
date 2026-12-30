import MathProofs.DyadicRank.StoredHitTranscript

/-! Both banks start dirty. Image placement, pointer compaction and
sample addition together fit one explicit multiplier of the scan fee.
This does not price the logical update or the supply of flags. -/
noncomputable section
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (active scanFee)
variable {I J : Type} [LinearOrder I] [Fintype I] [LinearOrder J]
variable {A b q c k : ℕ} [Fact q.Prime] {m s : Bank}

def rate (A b : ℕ) := cellFee A b + A + unitCost A b

theorem image_le (A b d : ℕ) : imageCost A b d ≤ d^2*(cellFee A b + A) := by
  have h : d ≤ d^2 := by nlinarith
  refine le_trans ?_ (Nat.add_le_add le_rfl (Nat.mul_le_mul_right A h) |>.trans_eq
    (Nat.mul_add (d^2) (cellFee A b) A).symm)
  unfold imageCost
  exact le_of_eq (by ring)

theorem total_le (A b : ℕ) (R : I → Finset J) (q : ℕ) [Fact q.Prime] :
    let d := Fintype.card I
    imageCost A b d + ((∑ j ∈ active R, charge A b R j) +
      (StoredPivot.run (ZMod q) R).length*imageCost A b d) ≤ scanFee (ZMod q) R * rate A b := by
  intro d
  let t := (StoredPivot.run (ZMod q) R).length
  have hd : d^2+t*d^2 ≤ scanFee (ZMod q) R :=
    Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_left t
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_left _ _)))
  have hm := Nat.mul_le_mul_right (cellFee A b+A) hd
  rw [add_mul,mul_assoc] at hm
  have hw := (Nat.add_le_add (image_le A b d)
    (Nat.mul_le_mul_left t (image_le A b d))).trans hm
  rw [rate,Nat.mul_add,← Nat.add_assoc,Nat.add_right_comm]
  exact Nat.add_le_add hw (charge_le (ZMod q) A b R)

set_option maxHeartbeats 1300000 in
theorem run_spec (hq : q ≤ 2^b) (R : I → Finset J)
    (flag : J → I → Bool) (hh : ∀ j i, flag j i = true ↔ j ∈ R i)
    (ha : 0 < A) (hm : c+Fintype.card I*(Fintype.card I*b) ≤ m.size)
    (hc : c+Fintype.card I*(Fintype.card I*b) < 2^A)
    (hk : k+Fintype.card I*A < 2^A) (hs : k+Fintype.card I*A ≤ s.size) :
    let z := run A b q c k flag ((active R).sort (· ≤ ·)) m s
    let d := Fintype.card I
    z.1 = StoredPivot.run (ZMod q) R ∧ Window c (c+d*(d*b)) m z.2.1 ∧
      Window k (k+d*A) s z.2.2.1 ∧ z.2.2.2 ≤ scanFee (ZMod q) R * rate A b := by
  let js := (active R).sort (· ≤ ·)
  obtain ⟨hp,hw,ht⟩ := refresh_spec hq (1 : Matrix I I (ZMod q)) hm hc
  obtain ⟨he,hu,hv,hf⟩ := scan_spec hq R flag hh ha (hm.trans_eq hw.size.symm) hc hk hs js 1 hp
  refine ⟨he,hw.trans hu,hv,(congrArg₂ Nat.add ht hf).trans_le ?_⟩
  have hn : js.Nodup := Finset.sort_nodup _ _
  have hj : js.toFinset = active R := by ext; simp [js]
  rw [← List.sum_toFinset _ hn,hj]
  exact total_le A b R q

end DyadicRank.StoredHit
