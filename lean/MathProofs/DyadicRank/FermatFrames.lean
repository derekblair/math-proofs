import MathProofs.DyadicRank.FermatRec

/-! Memory, traffic, addresses and control of the multiplication recursion of
`FermatRec`. Arrays live in memory, and the adders of `Bits` work on words
loaded from it and stored back. A shift or a word selection is wiring between
a load and a store, so the bits it moves are charged by them. An adder reads its
second operand from memory and its first from the register written by the adder
before it, and a constant is not read. An access to a word of `B` bits is
charged `B`, an address and one control step. A call at level `k` keeps its
arrays above a single frame for its inner products, which run one after
another, so the frame stack has fewer than `2^(k+7)` bits and an address of
`k+7` bits suffices. With a budget of `k` levels the traffic, addresses and
control stay below `700 (k+1)^2 2^k`. With the cells, the integer products of
`natMul` stay within `5200 N (⌈log₂ N⌉+2)^2`, again a `Batch.Rate`. -/
namespace DyadicRank.Fermat

/-- The accesses of one level outside its inner products, as the bit lengths
of the words loaded or stored. Each forward transform loads the `2^(half k)`
pieces of its operand and stores the weighted entries, and every butterfly of
the three transforms loads two entries and stores two. Each inner product
copies its two operands into the frame of the inner call and copies the
product back. The inverse transform is followed by a load and a store per
entry for the scaling shift. The split loads every entry and stores its
positive and negative part, and gathering loads every part and stores it into
a quarter word. These words have at most `wid k + 1` bits. Testing both
operands for `2^(2^k)`, the three additions and the fold of each gathering and
the final subtraction load and store `27` words of at most `2^k + wid k + 2`
bits. -/
def levelLog (k : ℕ) : List ℕ :=
  List.replicate (6 * half k * 2^(half k) + 19 * 2^(half k)) (wid k + 1) ++
    List.replicate 27 (2^k + wid k + 2)

/-- The schoolbook routine loads both operands and stores the product. -/
def baseLog (k : ℕ) : List ℕ := List.replicate 3 (2^k + 2)

/-- The frame of one level: five arrays of `2^(half k)` entries, the two
operands, the eight quarter words, their sums and the product. -/
def levelSpace (k : ℕ) := 5 * 2^(half k) * (wid k + 1) + 12 * (2^k + wid k + 2)

/-- The frame of the schoolbook routine: both operands and the product. -/
def baseSpace (k : ℕ) := 3 * (2^k + 2)

/-- The frame stack of a call with a budget of `n` levels. The inner products
of a level run one after another in a single frame below its own. -/
def spaceAt : ℕ → ℕ → ℕ
  | 0, k => baseSpace k
  | n+1, k => if 4 ≤ k then levelSpace k + spaceAt n (inner k) else baseSpace k

/-- The width of an address at level `k`. -/
abbrev addr (k : ℕ) := k + 7

/-- The bits of the accesses in `l`, with an address of `addr k` bits and one
control step for each. -/
def charge (k : ℕ) (l : List ℕ) := l.sum + l.length * (addr k + 1)

/-- The traffic, addresses and control of `mulAt` with a budget of `n` levels.
A negation of `2^(2^k) = -1` is charged like a whole level. -/
def layoutAt : ℕ → ℕ → ℕ
  | 0, k => charge k (baseLog k)
  | n+1, k =>
    if 4 ≤ k then 2^(half k) * layoutAt n (inner k) + charge k (levelLog k)
    else charge k (baseLog k)

section level
variable {k : ℕ}

theorem levelSpace_le (hk : 4 ≤ k) : levelSpace k ≤ 2^(k+6) := by
  have h₁ := pieces_wid hk
  have h₂ := pieces_le hk
  have h₃ := wid_le hk
  have h₄ : 2^4 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  rw [pow_succ] at h₂
  rw [pow_add]
  unfold levelSpace
  rw [mul_add, mul_one, mul_assoc]
  omega

/-- Every address of a call at level `k` has at most `addr k` bits. -/
theorem spaceAt_lt : ∀ n k, spaceAt n k < 2^(addr k)
  | 0, k => by
    rw [spaceAt, baseSpace, addr, pow_add]
    have := Nat.one_le_two_pow (n := k)
    omega
  | n+1, k => by
    rw [spaceAt]
    split
    next hk =>
      have ih := spaceAt_lt n (inner k)
      have h₁ : 2^(addr (inner k)) ≤ 2^(k+6) :=
        Nat.pow_le_pow_right (by decide) (by unfold addr; have := inner_lt hk; omega)
      have h₂ : 2^(addr k) = 2 * 2^(k+6) := by rw [addr, ← pow_succ']
      have := levelSpace_le hk
      omega
    next =>
      rw [baseSpace, addr, pow_add]
      have := Nat.one_le_two_pow (n := k)
      omega

theorem levelLog_sum (k : ℕ) : (levelLog k).sum =
    (6 * half k * 2^(half k) + 19 * 2^(half k)) * (wid k + 1) + 27 * (2^k + wid k + 2) := by
  rw [levelLog, List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul,
    smul_eq_mul]

theorem levelLog_length (k : ℕ) :
    (levelLog k).length = 6 * half k * 2^(half k) + 19 * 2^(half k) + 27 := by
  rw [levelLog, List.length_append, List.length_replicate, List.length_replicate]

/-- Polynomials against powers of two, from level three on. -/
theorem poly_le : ∀ i, 3 ≤ i → i * (2*i + 6) ≤ 6 * 2^i ∧ 2*i + 6 ≤ 2 * 2^i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ]
    have : 1 ≤ i := by omega
    constructor <;> nlinarith [ih.1, ih.2]

/-- The address and control charge per access is paid by the inner word length. -/
theorem addr_le (hk : 4 ≤ k) : half k * (addr k + 1) ≤ 6 * wid k ∧ addr k + 1 ≤ 2 * wid k := by
  have e := half_add_inner hk
  have hl := half_le_inner hk
  have hi : 3 ≤ inner k := by unfold inner half; omega
  obtain ⟨p₁, p₂⟩ := poly_le (inner k) hi
  have q₁ : half k * (k + 8) ≤ inner k * (2 * inner k + 6) :=
    Nat.mul_le_mul hl (by omega)
  show half k * (k + 8) ≤ 6 * 2^(inner k) ∧ k + 8 ≤ 2 * 2^(inner k)
  exact ⟨by omega, by omega⟩

/-- The charge of one level, per bit of its words. -/
theorem level_le (hk : 4 ≤ k) : charge k (levelLog k) ≤ 12 * (k * 2^k) + 520 * 2^k := by
  have h₁ := pieces_wid hk
  have h₂ := pieces_le hk
  have h₃ := wid_le hk
  have h₄ : 2 * half k ≤ k + 2 := by unfold half; omega
  have h₅ : 2^4 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  obtain ⟨a₁, a₂⟩ := addr_le hk
  have h₆ : half k ≤ wid k := by
    have := half_le_inner hk
    have := Nat.lt_two_pow_self (n := inner k)
    rw [wid]
    omega
  have h₇ : addr k + 1 ≤ 2^k := by
    rw [addr]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    rw [pow_add]
    have := Nat.lt_two_pow_self (n := j)
    omega
  rw [pow_succ] at h₂
  unfold charge
  rw [levelLog_sum, levelLog_length]
  set n := 2^(half k)
  set K := wid k
  set A := addr k + 1
  set h := half k
  set P := 2^k
  have m₁ : h * n * K = 4 * (h * P) := by rw [mul_assoc, h₁]; ring
  have m₂ : 6 * (h * P) ≤ 3 * (k * P) + 6 * P := by
    have := Nat.mul_le_mul_right P h₄
    rw [add_mul] at this
    nlinarith
  have m₃ : h * n ≤ 4 * P := by
    have := Nat.mul_le_mul_right n h₆
    rw [mul_comm K n, h₁] at this
    exact this
  have m₄ : h * n * A ≤ 24 * P := by
    have := Nat.mul_le_mul_right n a₁
    rw [show h * A * n = h * n * A by ring, show 6 * K * n = 6 * (n * K) by ring, h₁] at this
    omega
  have m₅ : n * A ≤ 8 * P := by
    have := Nat.mul_le_mul_left n a₂
    rw [show n * (2 * K) = 2 * (n * K) by ring, h₁] at this
    omega
  have m₆ : 27 * A ≤ 27 * P := Nat.mul_le_mul_left 27 h₇
  have e : (6 * h * n + 19 * n) * (K + 1) + 27 * (P + K + 2) + (6 * h * n + 19 * n + 27) * A =
      6 * (h * n * K) + 6 * (h * n) + 19 * (n * K) + 19 * n + 27 * P + 27 * K + 54 +
        6 * (h * n * A) + 19 * (n * A) + 27 * A := by ring
  rw [e, m₁, h₁]
  omega

end level

theorem layoutAt_three (n : ℕ) : layoutAt n 3 = 63 := by
  cases n <;> simp [layoutAt, charge, baseLog, addr]

theorem layoutAt_four (n : ℕ) : layoutAt (n+1) 4 = 7746 := by
  rw [layoutAt, ite_eq_left (le_refl 4), show inner 4 = 3 from rfl, layoutAt_three, charge,
    levelLog_sum, levelLog_length]
  norm_num [half, inner, wid, addr]

/-- With `v` levels above level three, the traffic, addresses and control are
below `700 v^2 2^(v+3)`. -/
theorem layoutAt_le : ∀ (n v : ℕ), 1 ≤ v → v + 3 ≤ n →
    layoutAt n (v+3) + 2^(v+3) * (12 * v + 200) ≤ 700 * (v^2 * 2^(v+3))
  | 0, _, _, h => absurd h (by omega)
  | n+1, v, hv, hn => by
    rcases Nat.eq_or_lt_of_le hv with rfl | hv2
    · rw [layoutAt_four]
      decide
    have hk : 4 ≤ v + 3 := by omega
    obtain ⟨v', hin⟩ : ∃ v', inner (v+3) = v' + 3 := ⟨inner (v+3) - 3, by unfold inner half; omega⟩
    have hv' : 1 ≤ v' := by unfold inner half at hin; omega
    have hlo : 2 * v' ≤ v := by unfold inner half at hin; omega
    have hhi : v ≤ 2 * v' + 1 := by unfold inner half at hin; omega
    have hn' : v' + 3 ≤ n := by have := inner_lt hk; omega
    have ih := layoutAt_le n v' hv' hn'
    rw [layoutAt, ite_eq_left hk, hin]
    have hpw : 2^(half (v+3)) * 2^(v'+3) = 4 * 2^(v+3) := by
      rw [← pow_add, ← hin, half_add_inner hk, pow_add]
      ring
    have ha : 2^(half (v+3)) * layoutAt n (v'+3) + 48 * (v' * 2^(v+3)) + 800 * 2^(v+3) ≤
        2800 * (v'^2 * 2^(v+3)) := by
      have := Nat.mul_le_mul_left (2^(half (v+3))) ih
      have e₁ : 2^(half (v+3)) * (layoutAt n (v'+3) + 2^(v'+3) * (12 * v' + 200)) =
          2^(half (v+3)) * layoutAt n (v'+3) + 48 * (v' * 2^(v+3)) + 800 * 2^(v+3) := by
        rw [mul_add, ← mul_assoc, hpw]
        ring
      have e₂ : 2^(half (v+3)) * (700 * (v'^2 * 2^(v'+3))) = 2800 * (v'^2 * 2^(v+3)) := by
        rw [show 2^(half (v+3)) * (700 * (v'^2 * 2^(v'+3))) =
          700 * (v'^2 * (2^(half (v+3)) * 2^(v'+3))) by ring, hpw]
        ring
      rwa [e₁, e₂] at this
    have hb : charge (v+3) (levelLog (v+3)) ≤ 12 * (v * 2^(v+3)) + 556 * 2^(v+3) := by
      have := level_le hk
      rw [add_mul] at this
      omega
    have hc : 4 * (v'^2 * 2^(v+3)) ≤ v^2 * 2^(v+3) := by
      rw [← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      have := Nat.pow_le_pow_left hlo 2
      rw [mul_pow] at this
      omega
    have hd : v * 2^(v+3) ≤ 2 * (v' * 2^(v+3)) + 2^(v+3) := by
      have := Nat.mul_le_mul_right (2^(v+3)) hhi
      rw [add_mul, mul_assoc, one_mul] at this
      exact this
    rw [show 2^(v+3) * (12 * v + 200) = 12 * (v * 2^(v+3)) + 200 * 2^(v+3) by ring]
    omega

/-- With a budget of `k` levels the traffic, addresses and control stay below
`700 (k+1)^2 2^k`. -/
theorem layoutMod_le (k : ℕ) : layoutAt k k ≤ 700 * (k+1)^2 * 2^k := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k <;> decide
  · obtain ⟨v, rfl⟩ : ∃ v, k = v + 3 := ⟨k - 3, by omega⟩
    have := layoutAt_le (v+3) v (by omega) le_rfl
    have hv : v^2 ≤ (v+3+1)^2 := Nat.pow_le_pow_left (by omega) 2
    have := Nat.mul_le_mul_right (2^(v+3)) hv
    nlinarith

/-- The integer products of `natMul`, charged with their cells and with the
traffic, addresses and control of the recursion. -/
def framedMul (N x y : ℕ) : ℕ × ℕ :=
  ((natMul N x y).1,
    (natMul N x y).2 + if N = 0 then 0 else layoutAt (Nat.clog 2 N + 1) (Nat.clog 2 N + 1))

/-- The charge of `framedMul` on `N`-bit operands. -/
def framedRate (N : ℕ) := 5200 * N * (Nat.clog 2 N + 2)^2

theorem framedMul_spec (N x y : ℕ) (hx : x < 2^N) (hy : y < 2^N) :
    (framedMul N x y).1 = x * y ∧ (framedMul N x y).2 ≤ framedRate N := by
  obtain ⟨h₁, h₂⟩ := natMul_spec N x y hx hy
  refine ⟨h₁, ?_⟩
  unfold framedMul framedRate
  unfold rate at h₂
  by_cases hN : N = 0
  · subst hN
    simp only [ite_true, add_zero]
    simpa using h₂
  rw [ite_eq_right hN]
  have hc' := two_pow_clog_lt (Nat.one_le_iff_ne_zero.mpr hN)
  have hl := layoutMod_le (Nat.clog 2 N + 1)
  generalize Nat.clog 2 N = c at hc' hl h₂ ⊢
  have hK : 2^(c+1) = 2 * 2^c := by rw [pow_succ]; ring
  rw [hK, show c + 1 + 1 = c + 2 by ring] at hl
  have : 700 * (c+2)^2 * (2 * 2^c) ≤ 700 * (c+2)^2 * (4 * N) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : 700 * (c+2)^2 * (4 * N) = 2800 * N * (c+2)^2 := by ring
  have e' : 5200 * N * (c+2)^2 = 2400 * N * (c+2)^2 + 2800 * N * (c+2)^2 := by ring
  omega

theorem framedRate_spec : Batch.Rate framedRate where
  mono a b h := by
    unfold framedRate
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.clog_mono_right 2 h) 2) 2)
  super a b := by
    unfold framedRate
    have ha : (Nat.clog 2 a + 2)^2 ≤ (Nat.clog 2 (a+b) + 2)^2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.le_add_right a b)) 2) 2
    have hb : (Nat.clog 2 b + 2)^2 ≤ (Nat.clog 2 (a+b) + 2)^2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.le_add_left b a)) 2) 2
    calc 5200 * a * (Nat.clog 2 a + 2)^2 + 5200 * b * (Nat.clog 2 b + 2)^2
        ≤ 5200 * a * (Nat.clog 2 (a+b) + 2)^2 + 5200 * b * (Nat.clog 2 (a+b) + 2)^2 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb)
      _ = 5200 * (a+b) * (Nat.clog 2 (a+b) + 2)^2 := by ring

theorem rate_le_framed (N : ℕ) : rate N ≤ framedRate N := by
  unfold rate framedRate
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- The recursion as a multiplication routine charged with its frames. -/
def framed : Batch.Multiplier framedRate := ⟨framedMul, framedMul_spec⟩

/-- A product of `N`-bit operands uses fewer than `512 N` bits of memory. -/
theorem natMul_space (N : ℕ) (hN : 1 ≤ N) :
    spaceAt (Nat.clog 2 N + 1) (Nat.clog 2 N + 1) < 512 * N := by
  have h₁ := spaceAt_lt (Nat.clog 2 N + 1) (Nat.clog 2 N + 1)
  have h₂ := two_pow_clog_lt hN
  rw [addr, show Nat.clog 2 N + 1 + 7 = Nat.clog 2 N + 8 by ring, pow_add] at h₁
  omega

end DyadicRank.Fermat
