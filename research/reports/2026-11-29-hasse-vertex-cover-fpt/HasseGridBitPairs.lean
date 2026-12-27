import HasseEdgeAffineBits

/-! Add adjacent fields throughout a packed natural number at once.
The mask retains the low half of every double field. Its closed form
uses one shift and one division, regardless of the number of fields. -/
namespace HasseCounting.Stack.Minor.ParallelBits
set_option maxHeartbeats 1800000

def fields (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2^w + fields w n (x / 2^w)

private def mask (w n : ℕ) := ((1 <<< ((w+w)*n)) - 1) / (2^w+1)

private def copies (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (2^w-1) + 2^(w+w)*copies w n

private theorem mask_eq (w n : ℕ) : mask w n = copies w n := by
  have prod : copies w n * (2^w+1) + 1 = 2^((w+w)*n) := by
    induction n with
    | zero => simp [copies]
    | succ n ih =>
      have pos := Nat.two_pow_pos w
      rw [copies, Nat.mul_succ (w+w), pow_add 2 ((w+w)*n) (w+w), ← ih, pow_add 2 w w]
      generalize (2:ℕ)^w = u at pos ⊢
      cases u with
      | zero => omega
      | succ u =>
        rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring
  rw [mask, Nat.shiftLeft_eq, one_mul, ← prod, Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by positivity)]

def combine (w n x : ℕ) :=
  (x &&& mask w n) + ((x >>> w) &&& mask w n)

private theorem low (w n x : ℕ) :
    (x &&& mask w (n+1)) = x % 2^w + 2^(w+w) * ((x / 2^(w+w)) &&& mask w n) := by
  have step : mask w (n+1) = (2^w-1) + 2^(w+w)*mask w n := by
    rw [mask_eq, copies, mask_eq]
  have lt : (2:ℕ)^w - 1 < 2^(w+w) := by
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right w w)
    have pos := Nat.two_pow_pos w
    omega
  have div : mask w (n+1) / 2^(w+w) = mask w n := by
    rw [step, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, zero_add]
  have rem : mask w (n+1) % 2^(w+w) = 2^w - 1 := by
    rw [step, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  refine (Nat.mod_add_div (x &&& mask w (n+1)) (2^(w+w))).symm.trans ?_
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, rem, div, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_add_right w w))]

private theorem next (w n x : ℕ) :
    combine w (n+1) x = (x % 2^w + (x / 2^w) % 2^w) +
      2^(w+w) * combine w n (x / 2^(w+w)) := by
  have swap : x / 2^w / 2^(w+w) = x / 2^(w+w) / 2^w := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm (2^w)]
  simp only [combine, Nat.shiftRight_eq_div_pow, low, swap]
  ring

theorem combine_fields (w n x : ℕ) :
    fields (w+w) n (combine w n x) = fields w (2*n) x ∧
      combine w n x < 2^((w+w)*n) := by
  induction n generalizing x with
  | zero => simp [combine, mask_eq, copies, fields]
  | succ n ih =>
    have fit : x % 2^w + (x / 2^w) % 2^w < 2^(w+w) := by
      have a := Nat.mod_lt x (Nat.two_pow_pos w)
      have b := Nat.mod_lt (x / 2^w) (Nat.two_pow_pos w)
      rw [pow_add]
      generalize (2:ℕ)^w = u at a b ⊢
      cases u with
      | zero => omega
      | succ u =>
        simp only [Nat.succ_eq_add_one] at a b ⊢
        nlinarith
    obtain ⟨count,room⟩ := ih (x / 2^(w+w))
    rw [next]
    constructor
    · rw [fields, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fit,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt fit, zero_add, count,
        show 2*(n+1) = 2*n+1+1 by omega, fields, fields, Nat.div_div_eq_div_mul,
        ← pow_add, Nat.add_assoc]
    · rw [Nat.mul_succ (w+w), pow_add 2 ((w+w)*n) (w+w), Nat.mul_comm (2^((w+w)*n))]
      have h := Nat.mul_le_mul_left (2^(w+w)) (Nat.succ_le_of_lt room)
      rw [Nat.mul_succ] at h
      omega

end HasseCounting.Stack.Minor.ParallelBits
