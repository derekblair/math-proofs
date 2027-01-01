import MathProofs.DyadicRank.Bits

/-! Binary restoring division. For a fixed positive divisor, subtract
using a precomputed complement. Concatenating one bit to a register
and selecting on the high bit are separate from the column count. -/
namespace DyadicRank.Bits

def divide (b d : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _ => (0,0,0)
  | k+1, x =>
    let a := divide b d k (x/2)
    let r := 2*a.2.1 + x%2
    let t := adc (b+1) r (2^(b+1)-d) 0
    if t.1 < 2^(b+1) then (2*a.1, r, a.2.2+t.2)
    else (2*a.1+1, t.1 % 2^(b+1), a.2.2+t.2)

theorem divide_spec (b d : ℕ) (hd : 0 < d) (hb : d ≤ 2^b) (k x : ℕ) (hx : x < 2^k) :
    divide b d k x = (x/d, x%d, k*(b+1)) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [divide, show x = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hx
    let r := 2*(x/2 % d) + x%2
    let q := 2*(x/2 / d)
    have hr : r < 2*d := by
      have := Nat.mod_lt (x/2) hd
      unfold r
      omega
    have he : r+d*q = x := by
      unfold r q
      rw [mul_left_comm d 2]
      have := Nat.mod_add_div (x/2) d
      omega
    have hw : 2^(b+1) = 2^b * 2 := pow_succ _ _
    have ht := adc_spec (b+1) r (2^(b+1)-d) 0 (by omega) (by omega) (by decide)
    rw [divide, ih _ (by omega)]
    change (if (adc (b+1) r (2^(b+1)-d) 0).1 < 2^(b+1) then
        (q,r,k*(b+1)+(adc (b+1) r (2^(b+1)-d) 0).2)
      else (q+1,(adc (b+1) r (2^(b+1)-d) 0).1 % 2^(b+1),
        k*(b+1)+(adc (b+1) r (2^(b+1)-d) 0).2)) = _
    simp only [ht, Nat.add_zero, Nat.succ_mul]
    by_cases h : r < d
    · obtain ⟨ha,hc⟩ := (Nat.div_mod_unique hd).mpr ⟨he,h⟩
      rw [ite_eq_left (by omega), ha, hc]
    · have hu : r-d + d*(q+1) = x := by rw [Nat.mul_succ]; omega
      obtain ⟨ha,hc⟩ := (Nat.div_mod_unique hd).mpr ⟨hu, by omega⟩
      rw [ite_eq_right (by omega), ha, hc, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega), show r+(2^(b+1)-d)-2^(b+1) = r-d by omega]

end DyadicRank.Bits
