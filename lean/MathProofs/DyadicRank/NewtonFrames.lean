import MathProofs.DyadicRank.Reciprocal

/-! Memory, traffic, addresses and control of Newton division outside its
multiplications, which a multiplication routine charges itself. As in
`FermatFrames`, words are loaded into the adders and stored back, a shift or a
word selection is wiring between a load and a store, and every access is
charged its bits, an address and one control step. A level of the reciprocal
at `n` bits keeps ten words of at most `3n+8` bits above the frames of the
deeper levels, so its frame stack has at most `200 n` bits and an address of
`bits n + 8` bits suffices. Each level makes 60 accesses, so the reciprocal adds
at most `2250 n`. A division adds at most `2900 S` for operands of total length
`S ≥ 1`, and with its cells it is charged `framedRate M S = M (36 S) + 3044 S`,
again a rate. -/
namespace DyadicRank.Newton
open Batch

/-- The accesses of one level of `recipAt` at `n` bits outside its three
multiplications. The level loads `a`, stores its top bits for the inner call
and copies the inner reciprocal back. Each multiplication receives copies of
its two operands and returns a copy of its product. The first subtraction
loads two words and stores one, the second loads one and stores one, each of
the eight rounds of `fix` loads and stores its remainder and its count, and the
result is stored. All words have at most `3n+8` bits. -/
def levelLog (n : ℕ) : List ℕ := List.replicate 60 (3 * n + 8)

/-- The frame stack of `recipAt` with a budget of `f` levels at `n` bits: ten
words of at most `3n+8` bits per level. -/
def frameAt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => if n ≤ 1 then 0 else 10 * (3 * n + 8) + frameAt f (n - n / 2)

/-- The width of an address of a frame at `n` bits. -/
abbrev addr (n : ℕ) := bits n + 8

/-- The bits of the accesses in `l`, with an address of `addr n` bits and one
control step for each. -/
def charge (n : ℕ) (l : List ℕ) := l.sum + l.length * (addr n + 1)

/-- The traffic, addresses and control of `recipAt` outside its
multiplications. At one bit the reciprocal is the constant `4^n`. -/
def layoutAt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => if n ≤ 1 then 0 else layoutAt f (n - n / 2) + charge n (levelLog n)

theorem bits_le_self (n : ℕ) : bits n ≤ n := bits_le Nat.lt_two_pow_self

theorem frameAt_le : ∀ f n, frameAt f n ≤ 200 * n
  | 0, n => by simp [frameAt]
  | f+1, n => by
    rw [frameAt]
    split
    next => exact Nat.zero_le _
    next =>
      have := frameAt_le f (n - n / 2)
      omega

/-- Every address of the frames of `recipAt` at `n` bits has at most `addr n` bits. -/
theorem frameAt_lt (f n : ℕ) : frameAt f n < 2^(addr n) := by
  have h₁ := frameAt_le f n
  have h₂ := lt_two_pow n
  rw [addr, pow_add, show (2:ℕ)^8 = 256 by norm_num]
  omega

theorem charge_level (n : ℕ) : charge n (levelLog n) ≤ 240 * n + 1020 := by
  have := bits_le_self n
  rw [charge, levelLog, List.sum_replicate, List.length_replicate, smul_eq_mul, addr]
  omega

/-- The reciprocal at `n` bits adds at most `2250 n` beyond its multiplications. -/
theorem layoutAt_le : ∀ f n, layoutAt f n ≤ 2250 * n
  | 0, n => by simp [layoutAt]
  | f+1, n => by
    rw [layoutAt]
    split
    next => exact Nat.zero_le _
    next =>
      have := layoutAt_le f (n - n / 2)
      have := charge_level n
      omega

/-- The accesses of `divmod` outside `recip` and its two multiplications. The
shifted divisor is stored for `recip` and the reciprocal copied back. Each
multiplication receives copies of its operands and returns a copy of its
product. The quotient is loaded from the top bits of the first product and
stored, the two subtractions and the increment load their operands and store
their results, and the quotient and the remainder are stored. All words have at
most `3S+8` bits. -/
def divLog (S : ℕ) : List ℕ := List.replicate 28 (3 * S + 8)

/-- The frame of `divmod`: ten words of at most `3S+8` bits above the frames of
`recip`. -/
def divSpace (S : ℕ) := 10 * (3 * S + 8) + frameAt S S

/-- Every address of the frames of `divmod` has at most `addr S` bits. -/
theorem divSpace_lt (S : ℕ) : divSpace S < 2^(addr S) := by
  have h₁ := frameAt_le S S
  have h₂ := lt_two_pow S
  rw [divSpace, addr, pow_add, show (2:ℕ)^8 = 256 by norm_num]
  omega

/-- The traffic, addresses and control of `divmod` outside its multiplications. -/
def divLayout (S : ℕ) := layoutAt S S + charge S (divLog S)

theorem divLayout_le (S : ℕ) (hS : 1 ≤ S) : divLayout S ≤ 2900 * S := by
  have h₁ := layoutAt_le S S
  have h₂ := bits_le_self S
  rw [divLayout, charge, divLog, List.sum_replicate, List.length_replicate, smul_eq_mul, addr]
  omega

variable {M : ℕ → ℕ}

/-- The charge of Newton division with its frames on operands of total length `S`. -/
def framedRate (M : ℕ → ℕ) (S : ℕ) := rate M S + 2900 * S

theorem framedRate_spec (hM : Rate M) : Rate (framedRate M) where
  mono a b h := Nat.add_le_add ((rate_spec hM).mono h) (Nat.mul_le_mul_left _ h)
  super a b := by
    have := (rate_spec hM).super a b
    unfold framedRate
    rw [mul_add]
    omega

theorem le_framedRate (hM : Rate M) (S : ℕ) : M S ≤ framedRate M S :=
  (le_rate hM S).trans (Nat.le_add_right _ _)

/-- Newton division charged with its cells and with the traffic, addresses and
control of its frames. -/
def framed (m : Multiplier M) (hM : Rate M) : Divider (framedRate M) :=
  ⟨fun x q => ((divmod m x q).2.1, (divmod m x q).2.2 + divLayout (bits x + bits q)),
    fun x q hq => by
      obtain ⟨-, h₁, h₂⟩ := divmod_spec hM m x q hq
      have h₃ := divLayout_le (bits x + bits q) (by have := (bits_lo hq).1; omega)
      exact ⟨h₁, Nat.add_le_add h₂ h₃⟩⟩

end DyadicRank.Newton
