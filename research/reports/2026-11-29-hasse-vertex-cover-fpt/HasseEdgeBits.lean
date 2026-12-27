import HasseGridPairs

/-! Count set bits in the grid endpoint determinants by bytes. For a
negative determinant -x, complement the bits of x-1. This avoids both
the padded word and a second scan to find the first set bit. -/
namespace HasseCounting.Stack.Minor
open HasseVertexCoverFPT
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

private theorem one_bit : ones 1 = 1 := by
  have digits : Nat.digits 2 1 = [1] := by
    exact Nat.digits_add 2 (by decide) _ _ (by decide : 1 < 2)
      (by decide : 1 ≠ 0 ∨ (0 : ℕ) ≠ 0)
  rw [ones, encodeCount, digits] <;> rfl

private theorem split_bits (x w : ℕ) :
    ones x = ones (x % 2^w) + ones (x / 2^w) := by
  have h := ones_join (w := w) (x := x % 2^w) (Nat.mod_lt _ (by positivity)) (x / 2^w)
  rwa [Nat.mod_add_div] at h

private def lowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2 + lowBits n (x / 2)

private theorem lowBits_eq (n x : ℕ) (hx : x < 2^n) : lowBits n x = ones x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [lowBits, show x = 0 by omega, ones, encodeCount]
  | succ n ih =>
    rw [pow_succ] at hx
    have bit : ones (x % 2) = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h|h
      · simp [h, ones, encodeCount]
      · rw [h, one_bit]
    rw [lowBits, ih (x / 2) (by omega), ← bit]
    exact (split_bits x 1).symm

-- Hex digit i, numbered from the right, is the bit count of byte i.
private def counts : ℕ :=
  0x6554544354434332544343324332322154434332433232214332322132212110 +
  0x7665655465545443655454435443433265545443544343325443433243323221 * 2^256 +
  0x7665655465545443655454435443433265545443544343325443433243323221 * 2^512 +
  0x8776766576656554766565546554544376656554655454436554544354434332 * 2^768

private def byteCount (x : ℕ) := counts / 2^(4*x) % 16

private theorem byteCount_eq (x : ℕ) (hx : x < 256) : byteCount x = ones x := by
  have table : (List.range 256).all (fun i => decide (byteCount i = lowBits 8 i)) = true := by
    decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp table x (List.mem_range.mpr hx))
  exact h.trans (lowBits_eq 8 x hx)

-- Fuel controls the switch to ordinary digits. Exhaustion leaves the
-- rest of the integer in the sum, even if it exceeds the endpoint sizes.
private def countBytes : ℕ → ℕ → ℕ
  | 0, x => ones x
  | n+1, x => if x = 0 then 0 else byteCount (x % 256) + countBytes n (x / 256)

private theorem countBytes_eq (n x : ℕ) : countBytes n x = ones x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases h : x = 0
    · simp [countBytes, h, ones, encodeCount]
    rw [countBytes, ite_eq_right h, byteCount_eq _ (Nat.mod_lt _ (by decide)), ih]
    exact (split_bits x 8).symm

private theorem predecessor_bits (x : ℕ) :
    0 < x → ones x + valuation x = ones (x-1) + 1 := by
  have even (k : ℕ) : ones (2*k) = ones k := by
    simpa only [pow_one] using ones_scale 1 k
  have odd (k : ℕ) : ones (1+2*k) = 1 + ones k := by
    simpa only [pow_one, one_bit] using ones_join (w := 1) (x := 1) (by decide) k
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro pos
    let y := x / 2
    have parity : x = 2*y ∨ x = 1+2*y := by omega
    rcases parity with eq|eq
    · have hy : 0 < y := by omega
      have prev := ih y (by omega) hy
      have v : valuation (2*y) = valuation y + 1 := by
        simpa only [pow_one] using valuation_scale hy 1
      rw [show x-1 = 1+2*(y-1) by omega, eq, even, v, odd]
      omega
    · have v : valuation (1+2*y) = 0 := by simpa using valuation_factor 0 y
      rw [show x-1 = 2*y by omega, eq, odd, v, even]
      omega

def fastInspection (W : ℕ) (z : ℤ) : ℕ :=
  if z = 0 then 2 else if z < 0 then
    W + 1 - countBytes 64 (z.natAbs - 1)
  else countBytes 64 z.natAbs

theorem fastInspection_eq (W : ℕ) (z : ℤ) : fastInspection W z = compactInspection W z := by
  by_cases h : z = 0
  · simp [h, fastInspection, compactInspection]
  have p : 0 < z.natAbs := by omega
  simp only [fastInspection, compactInspection, ite_eq_right h, countBytes_eq,
    predecessor_bits _ p]
  split <;> omega

end HasseCounting.Stack.Minor
