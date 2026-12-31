import MathProofs.DyadicRank.StoredTransitRoom

/-! Bound transport using the signed quota once, even though
the callee is read at every leaf. The local writer and the
signed writer have separate charges. -/
noncomputable section
namespace DyadicRank.StoredTransit
open Batch (bits bits_mono)
open StoredRam (address)
open StoredSink (width_le)
open StoredSource (capacity unitFee)
open StoredBatch.Packed (access port)
open MomentPacked.Cursor (columns setup)
open DyadicRank.Cache.Slots (transfer)
open StoredJet (Program)
open StoredLayer (share footprint)
variable {n p L : ℕ} {P : Program (n+n) p}

def reserve (n p L : ℕ) :=
  let J := share p L
  let w := address n p L
  L * (rate (bits (capacity (n+n) p J)) J (address (n+n) p J) w + w)

theorem fee_le (z : Cache P) (hf : footprint P ≤ share p L)
    (hz : z.B = bits (capacity (n+n) p (share p L))) {w : ℕ} (hw : w ≤ address n p L) :
    p.factorial * fee z w ≤ reserve n p L := by
  let J := share p L
  have ht : z.count ≤ J := by
    rw [z.valid]
    unfold footprint at hf
    change P.code.length+1 ≤ share p L
    omega
  have hu : P.k+1 ≤ J := by
    unfold footprint at hf
    change P.k+1 ≤ share p L
    omega
  have ha := width_le (n+n) p hu
  have hi := bits_mono ht
  let W := address n p L
  let R := rate (bits (capacity (n+n) p J)) J (address (n+n) p J) W
  have hr : rate z.B z.count (StoredNumber.width (n+n) p P.k) w ≤ R := by
    rw [hz]
    dsimp only [R,W,J,rate,unitFee,access,port,columns,setup,StoredSource.width,transfer]
    gcongr
  have hf' : p.factorial*z.count ≤ L :=
    (Nat.mul_le_mul_left _ ht).trans ((Nat.mul_comm _ _).trans_le (Nat.div_mul_le_self _ _))
  have hc : w ≤ z.count*W :=
    hw.trans (Nat.le_mul_of_pos_left W (by rw [z.valid]; omega))
  calc
    _ ≤ p.factorial*(z.count*W+z.count*R) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hc (Nat.mul_le_mul_left _ hr))
    _ = p.factorial*z.count*(R+W) := by ring
    _ ≤ L*(R+W) := Nat.mul_le_mul_right _ hf'

end DyadicRank.StoredTransit
