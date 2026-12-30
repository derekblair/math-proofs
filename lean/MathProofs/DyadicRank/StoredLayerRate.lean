import MathProofs.DyadicRank.StoredLayerTable

/-! Use the same map bank at each stage of a sequence. The uniform
rate covers a label installation with one extra base addition, a
lookup with decoding, cursor motions and control tags. -/
noncomputable section
namespace DyadicRank.StoredLayer
open Batch (bits bits_mono)
open StoredNumber (labelFee backFee)
variable {d D : ℕ}

theorem top_le (j n p k : ℕ) (hd : d ≤ D) : top j n p k d ≤ top j n p k D :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _

theorem unit_le (j n p k : ℕ) (hd : d ≤ D) : unit j n p k d ≤ unit j n p k D := by
  have ha := bits_mono (top_le j n p k hd)
  have hb := bits_mono hd
  unfold unit StoredBatch.Packed.port MomentPacked.Cursor.columns MomentPacked.Cursor.setup
  gcongr

def rate (j n p k D : ℕ) :=
  unit j n p k D + labelFee n p k + backFee n p k + bits (k+1) + 6

theorem bound_le (j n p k c : ℕ) (hd : d ≤ D) :
    bound j n p k d c + d*bits (k+1) ≤ (d+c+1)*rate j n p k D := by
  let w := bits (k+1)
  let u := unit j n p k d
  let R := rate j n p k D
  have hu := unit_le j n p k hd
  have ha : u+labelFee n p k+w ≤ R := by unfold R rate u w; omega
  have hb : 6+w+(u+backFee n p k) ≤ R := by unfold R rate u w; omega
  have hc : 3+w ≤ R := by unfold R rate w; omega
  have he : c/2*(u+backFee n p k) ≤ c*(u+backFee n p k) :=
    Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ d*(u+labelFee n p k+w) + c*(6+w+(u+backFee n p k)) + (3+w) := by
      dsimp only [bound,u,w] at he ⊢
      simp only [Nat.mul_add] at he ⊢
      omega
    _ ≤ d*R+c*R+R := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ha)
      (Nat.mul_le_mul_left _ hb)) hc
    _ = _ := by rw [Nat.succ_mul,Nat.add_mul]

end DyadicRank.StoredLayer
