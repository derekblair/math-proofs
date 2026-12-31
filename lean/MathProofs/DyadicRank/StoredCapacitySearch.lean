import MathProofs.DyadicRank.TileController
import MathProofs.DyadicRank.MomentLocalRank

/-! Form the largest word whose fifth power is strictly below a
positive target. The final increment also handles perfect fifth
powers. The shifts are wiring. Charge both ripple additions and
the test even when a proposed bit is left clear. -/
namespace DyadicRank.StoredCapacity
open Batch (bits lt_two_pow)
open TileController (below below_spec power power_spec)
variable {A x k j z : ℕ}

def digitFee (A : ℕ) := A + 5*(2*A*A) + A

def descend (A x : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, z => Bits.adc A z 0 1
  | j+1, z =>
    let u := Bits.adc A z (2^j) 0
    let t := power A u.1 5
    let d := below A t.1 x
    let a := descend A x j (if d.1 then u.1 else z)
    (a.1,u.2+t.2+d.2+a.2)

theorem descend_spec (hx : x < 2^A)
    (hcut : ∀ i : ℕ, k ≤ i ↔ x ≤ i^5)
    (hlo : z < k) (hhi : k ≤ z+2^j) (hfit : (z+2^j)^5 ≤ 2^A) :
    descend A x j z = (k,j*digitFee A+A) := by
  induction j generalizing z with
  | zero =>
    rw [pow_zero] at hhi hfit
    have ht : z+1 ≤ (z+1)^5 := (pow_one _).symm.le.trans
      (Nat.pow_le_pow_right (Nat.succ_pos z) (by decide : 1 ≤ 5))
    rw [descend,Bits.adc_spec A z 0 1 (by omega) (Nat.two_pow_pos _) (by decide)]
    exact Prod.ext (by simpa only [Nat.add_zero] using (show z+1 = k by omega)) (by simp)
  | succ j ih =>
    let u := z+2^j
    have hp := Nat.two_pow_pos j
    have hl : 1 ≤ u := by unfold u; omega
    have he : z+2^(j+1) = u+2^j := by unfold u; rw [pow_succ]; omega
    rw [he] at hhi hfit
    have ht : u^5 < 2^A :=
      (pow_lt_pow_left₀ (show u < u+2^j by omega) (Nat.zero_le _) (by decide : (5:ℕ) ≠ 0)).trans_le hfit
    have hu : u < 2^A := ((pow_one _).symm.le.trans
      (Nat.pow_le_pow_right hl (by decide : 1 ≤ 5))).trans_lt ht
    have hd : Bits.adc A z (2^j) 0 = (u,A) := by
      unfold u at hu ⊢
      rw [Bits.adc_spec A z (2^j) 0 (by omega) (by omega) (by decide),Nat.add_zero]
    have hc : x ≤ u^5 ↔ k ≤ u := (hcut u).symm
    have hr : descend A x j (if decide (u^5 < x) then u else z) =
        (k,j*digitFee A+A) := by
      by_cases h : u^5 < x
      · rw [decide_eq_true h,ite_true]
        exact ih (by omega) hhi hfit
      · rw [decide_eq_false h,Bool.false_eq_true,ite_false]
        exact ih hlo (hc.mp (by omega))
          ((Nat.pow_le_pow_left (show z+2^j ≤ u+2^j by unfold u; omega) 5).trans hfit)
    simp only [descend,hd,power_spec A u 5 hl ht,below_spec _ _ _ ht hx,hr,
      Nat.succ_mul j,digitFee,Nat.add_assoc]
    omega

def width (v m s : ℕ) := 1+m*bits v+s

def fee (B m : ℕ) := m*(2*B*B) + (B*digitFee (5*B)+5*B)

/-- The target is the product of a power and a left shift. -/
def radical (v m s : ℕ) :=
  let B := width v m s
  let t := power B v m
  let z := descend (5*B) (t.1*2^s) B 0
  (z.1,t.2+z.2)

theorem radical_spec {v m s : ℕ} (hv : 1 ≤ v)
    (hcut : ∀ i : ℕ, k ≤ i ↔ v^m*2^s ≤ i^5) :
    radical v m s = (k,fee (width v m s) m) := by
  let B := width v m s
  have hu : v^m < 2^(1+m*bits v) :=
    (lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide) (MomentLocal.power_bits v m))
  have hx : v^m*2^s < 2^B := by
    rw [show B = 1+m*bits v+s from rfl,pow_add]
    exact Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos _)
  have hp : 0 < v^m*2^s := Nat.mul_pos (pow_pos hv _) (Nat.two_pow_pos _)
  have h₀ : 0 < k := by
    by_contra! h
    have hh := (hcut 0).mp h
    rw [show (0:ℕ)^5 = 0 by decide] at hh
    omega
  have h₁ : k ≤ 0+2^B := by
    rw [Nat.zero_add]
    exact (hcut _).mpr (hx.le.trans ((pow_one _).symm.le.trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos B) (by decide : 1 ≤ 5))))
  have ht : v^m*2^s < 2^(5*B) :=
    hx.trans_le (Nat.pow_le_pow_right (by decide) (show B ≤ 5*B by omega))
  have hw : (0+2^B)^5 ≤ 2^(5*B) := by rw [Nat.zero_add,← pow_mul,Nat.mul_comm B 5]
  have ha : v^m < 2^B := hu.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ s))
  dsimp only [radical]
  rw [power_spec _ _ _ hv ha]
  exact congrArg (fun z : ℕ × ℕ => (z.1,m*(2*B*B)+z.2))
    (descend_spec ht hcut h₀ h₁ hw)

end DyadicRank.StoredCapacity
