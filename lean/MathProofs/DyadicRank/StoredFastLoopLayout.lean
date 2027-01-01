import MathProofs.DyadicRank.StoredFastLoopAccess

/-! The sorted keys, pool, square, sample, selected identifiers and
transcript occupy consecutive regions. The spare sort buffer can
follow them. The base of the bit region need not be word aligned. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access

def Fits (a m : ℕ) : Site → Prop
  | .key p => p < m
  | .pool i => i < a
  | .mat k => k < a*a
  | .sampleCell i => i < a
  | .idSlot r => r < a
  | .record k => k < a*(a+1)

def word (a m : ℕ) : Site → ℕ
  | .key p => p
  | .pool i => m + i
  | .mat k => m + a + k
  | .sampleCell i => m + a + a*a + i
  | .idSlot r => m + a + a*a + a + r
  | .record k => m + a + a*a + a + a + k

def total (a m : ℕ) := m + a + a*a + a + a + a*(a+1)

theorem with_spare (a m : ℕ) : total a m + m = 2*m + 2*a^2 + 4*a := by
  unfold total
  ring

variable {a m base w i j : ℕ} {s t : Site}

theorem word_lt (hs : Fits a m s) : word a m s < total a m := by
  cases s <;> simp only [Fits, word, total] at hs ⊢ <;> omega

set_option maxHeartbeats 600000 in
theorem word_inj (hs : Fits a m s) (ht : Fits a m t)
    (he : word a m s = word a m t) : s = t := by
  cases s <;> cases t <;> simp [Fits, word] at hs ht he ⊢ <;> omega

def bit (a m base w : ℕ) (s : Site) (i : ℕ) :=
  base + (w * word a m s + i)

theorem bit_bounds (hs : Fits a m s) (hi : i < w) (base : ℕ) :
    base ≤ bit a m base w s i ∧ bit a m base w s i < base + w * total a m := by
  have h := Nat.mul_le_mul_left w (Nat.succ_le_of_lt (word_lt hs))
  rw [Nat.mul_succ] at h
  unfold bit
  omega

theorem bit_inj (hs : Fits a m s) (ht : Fits a m t) (hi : i < w) (hj : j < w)
    (he : bit a m base w s i = bit a m base w t j) : s = t ∧ i = j := by
  unfold bit at he
  have h := Nat.add_left_cancel he
  have hd := congrArg (fun x : ℕ => x / w) h
  have hw : 0 < w := by omega
  simp only [Nat.mul_add_div hw, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.add_zero] at hd
  rw [hd] at h
  exact ⟨word_inj hs ht hd, Nat.add_left_cancel h⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access
