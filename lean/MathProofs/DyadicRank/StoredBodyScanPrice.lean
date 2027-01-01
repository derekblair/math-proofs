import MathProofs.DyadicRank.StoredBodyRadix
import MathProofs.DyadicRank.StoredBitPinPrice

/-! Include the extra scalar entry of the signed frame and a final
read at every position. The actual product width fits the earlier
quadratic allowance. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredBit.Pins Radix.Joint
variable (s : Shape)

def scanPrice (m : ℕ) (y : Pairs) :=
  let f := scan s m y
  f.columns + f.accesses + ((List.range m).map fun i => (Pins.read s.radius f i).2 + 1).sum

theorem scanPrice_eq (m : ℕ) (y : Pairs) :
    scanPrice s m y = s.count * turnFee s.digits (wide s) m +
      (m + s.count*(1+4*m)) + m*(wide s+1) := by
  have h := scan_spec s m y
  have hr : ((List.range m).map fun i => (Pins.read s.radius (scan s m y) i).2 + 1) =
      ((List.range m).map fun _ => wide s + 1) :=
    List.map_congr_left fun i hi => by rw [read_eq s y (List.mem_range.mp hi)]
  simp only [scanPrice,h.columns,h.accesses,s.screened_length,hr,List.map_const',
    List.sum_replicate,List.length_range,smul_eq_mul]

theorem fee_mono {k l : ℕ} (h : k ≤ l) (d m : ℕ) :
    turnFee d k m ≤ turnFee d l m := by
  have h₁ := Nat.mul_le_mul_left (4*(d+1)) h
  have h₂ := Nat.mul_le_mul_right (d+1) (Nat.mul_le_mul_left 2 h)
  have h₃ := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 h)
  unfold turnFee commonFee productFee seedFee siteFee valueFee
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left m (by omega))

theorem scanPrice_le (m : ℕ) (y : Pairs) :
    scanPrice s m y ≤ 32*(m+1)*s.precision^4 := by
  have h : wide s ≤ s.precision^2 := s.crt_width
  obtain ⟨_,_,ht,hd⟩ := s.unit_le
  rw [scanPrice_eq]
  refine le_trans ?_ (Pins.charge_le m
    (show s.digits + 1 ≤ s.precision by unfold Shape.precision; omega)
    (show s.count ≤ s.precision by unfold Shape.precision; omega))
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (fee_mono h _ _)) _)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ h))

end DyadicRank.StoredBody
