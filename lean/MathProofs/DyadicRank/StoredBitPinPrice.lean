import MathProofs.DyadicRank.StoredBitPinRead

/-! Charge each full-adder column and each word access as a full
step. Include a signed read at every site. The work that produces
the two residue views and the surrounding loop control are separate. -/
namespace DyadicRank.StoredBit
namespace Pins
open Radix.Joint

theorem digitFees {b A : ℕ} (hb : b + 1 ≤ A) :
    commonFee b (A ^ 2) ≤ 18 * A ^ 3 ∧ siteFee b (A ^ 2) ≤ 23 * A ^ 3 := by
  have hA : 1 ≤ A := by omega
  have h₂ : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right hA (by decide)
  have h₁ : A ≤ A ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hA (show 1 ≤ 3 by decide)
  have hp : Bits.productCost b ≤ 4 * A ^ 2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hb) (show b ≤ A by omega)).trans_eq (by ring)
  have hp' := hp.trans (Nat.mul_le_mul_left 4 h₂)
  have ha : WordSieve.addCost b ≤ 2 * A ^ 3 := Nat.mul_le_mul_left 2 (hb.trans h₁)
  have hr : 4 * (b + 1) * A ^ 2 ≤ 4 * A ^ 3 :=
    (Nat.mul_le_mul_right (A ^ 2) (Nat.mul_le_mul_left 4 hb)).trans_eq (by ring)
  have hw : 2 * A ^ 2 * (b + 1) ≤ 2 * A ^ 3 :=
    (Nat.mul_le_mul_left (2 * A ^ 2) hb).trans_eq (by ring)
  have hw' := (Nat.mul_le_mul_left (2 * A ^ 2) (Nat.le_succ b)).trans hw
  have hi : 2 * b * Bits.productCost b ≤ 8 * A ^ 3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show b ≤ A by omega)) hp).trans_eq (by ring)
  unfold commonFee seedFee productFee siteFee valueFee
  omega

theorem charge_le {b A t : ℕ} (n : ℕ) (hb : b + 1 ≤ A) (ht : t ≤ A) :
    t * turnFee b (A ^ 2) n + (n + t * (1 + 4 * n)) + n * (A ^ 2 + 1) ≤
      32 * (n + 1) * A ^ 4 := by
  have hA : 1 ≤ A := by omega
  have h₁ : 1 ≤ A ^ 4 := Nat.one_le_pow _ _ hA
  have h₂ : A ^ 2 ≤ A ^ 4 := Nat.pow_le_pow_right hA (by decide)
  have ht' : t ≤ A ^ 4 := ht.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hA (show 1 ≤ 4 by decide))
  obtain ⟨hc, hs⟩ := digitFees hb
  have hturn : t * turnFee b (A ^ 2) n ≤ (18 + n * 23) * A ^ 4 :=
    (Nat.mul_le_mul ht (Nat.add_le_add hc (Nat.mul_le_mul_left n hs))).trans_eq (by ring)
  have hacc := Nat.add_le_add (Nat.le_mul_of_pos_right n h₁)
    (Nat.mul_le_mul_right (1 + 4 * n) ht')
  have hlast := Nat.mul_le_mul_left n (Nat.add_le_add h₂ h₁)
  refine (Nat.add_le_add (Nat.add_le_add hturn hacc) hlast).trans ?_
  calc
    _ = (19 + 30 * n) * A ^ 4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Pins

namespace Shape
open Pins
variable (s : Shape)

def pinCharge (n : ℕ) (y : Pairs) :=
  let f := s.pinScan n y
  f.columns + f.accesses + ((List.range n).map fun i => (Pins.read s.radius f i).2 + 1).sum

theorem pinCharge_eq (n : ℕ) (y : Pairs) :
    s.pinCharge n y = s.count * turnFee s.digits s.machine.word n +
      (n + s.count * (1 + 4 * n)) + n * (s.machine.word + 1) := by
  have h := s.pinScan_spec n y
  have hr : ((List.range n).map fun i => (Pins.read s.radius (s.pinScan n y) i).2 + 1) =
      ((List.range n).map fun _ => s.machine.word + 1) :=
    List.map_congr_left fun i hi => by rw [s.pinRead_eq y (List.mem_range.mp hi)]
  simp only [pinCharge, h.columns, h.accesses, s.screened_length, hr, List.map_const',
    List.sum_replicate, List.length_range, smul_eq_mul]

def pinFactor (p : ℕ) := 32 * (p + 2) * (16 * heapFactor p) ^ 4

theorem pinCharge_le {n Q : ℕ} (y : Pairs) (hp : 1 ≤ s.p) (hn : n ≤ (s.p + 2) * s.n)
    (hQ : s.n + 1 ≤ Q) :
    s.pinCharge n y ≤ pinFactor s.p * Q * s.logSize ^ (s.p + 3) := by
  obtain ⟨-, -, ht, hb⟩ := s.unit_le
  have h₀ : n + 1 ≤ (s.p + 2) * Q := by
    have := Nat.mul_le_mul_left (s.p + 2) hQ
    rw [Nat.mul_succ] at this
    omega
  rw [s.pinCharge_eq]
  refine (charge_le n (show s.digits + 1 ≤ s.precision by unfold precision; omega)
    (show s.count ≤ s.precision by unfold precision; omega)).trans ?_
  have hl := s.log_min
  unfold precision unitSize pinFactor
  rw [← Nat.mul_assoc 16, Nat.mul_pow]
  have h₁ := Nat.pow_le_pow_right (show 0 < s.logSize by omega) (show 4 ≤ s.p + 3 by omega)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 32 h₀)
    (Nat.mul_le_mul_left ((16 * heapFactor s.p) ^ 4) h₁)).trans_eq (by ring)

theorem pin_bits {n Q : ℕ} (y : Pairs) (hp : 1 ≤ s.p) (hn : n ≤ (s.p + 2) * s.n)
    (hQ : s.n + 1 ≤ Q) :
    s.pinCharge n y * s.tariff ≤
      (pinFactor s.p * (600 * (16 * heapFactor s.p) ^ 7)) * Q * s.logSize ^ (s.p + 10) :=
  total_le (s.pinCharge_le y hp hn hQ) s.tariff_le

end Shape
end DyadicRank.StoredBit
