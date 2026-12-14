import MathProofs.FranklHeightSix.Published.Poonen

/-!
# Pair-collapse decomposition for bitmask families

Given a union-closed bitmask family `B ⊆ [0, 2^(k + 2))` whose top two bits `{k, k + 1}` carry
equal weight, `PairCollapse` splits `B` into four quarters according to bits `k` and `k + 1`:
* `part10 k B` and `part01 k B` (bits `k` and `k + 1` singly set), each a `k`-bit union-closed
  family;
* `collapsed k B = part00 k B ∪ (part11 k B + 2^k)`, a `(k + 1)`-bit union-closed family in which
  the pair `{k, k + 1}` is merged into a single bit `k` of doubled weight.

Also provides the 6-bit top-three-bit rotation `rotTop3` used for the double collapse of `3K₂`.
-/

namespace FranklHeightSix

namespace Poonen

open Finset

/-! ### 1. Bitwise arithmetic below and above `2 ^ k` -/

theorem testBit_add_mul_two_pow {k y c : ℕ} (hy : y < 2 ^ k) (j : ℕ) :
    (y + c * 2 ^ k).testBit j = if j < k then y.testBit j else c.testBit (j - k) := by
  by_cases hj : j < k
  · simp only [hj, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add, Nat.add_sub_of_le hj.le]
    have hdiv : (y + c * 2 ^ k) / 2 ^ j = y / 2 ^ j + c * 2 ^ (k - j) := by
      have hmul : c * 2 ^ k = 2 ^ j * (c * 2 ^ (k - j)) := by rw [hpow]; ring
      rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    have hsub : 1 ≤ k - j := by omega
    have heven : 2 ∣ c * 2 ^ (k - j) := by
      refine dvd_mul_of_dvd_right ?_ c
      rw [show k - j = (k - j - 1) + 1 by omega, Nat.pow_succ]
      exact dvd_mul_left 2 _
    rw [hdiv]
    obtain ⟨m, hm⟩ := heven
    rw [hm]
    have hmod : (y / 2 ^ j + 2 * m) % 2 = (y / 2 ^ j) % 2 := by omega
    rw [hmod]
  · simp only [hj, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hj)]
    have hdiv : (y + c * 2 ^ k) / 2 ^ k = c := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hy, zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]

theorem lor_lt_two_pow {k y₁ y₂ : ℕ} (h₁ : y₁ < 2 ^ k) (h₂ : y₂ < 2 ^ k) :
    Nat.lor y₁ y₂ < 2 ^ k := by
  refine Nat.lt_pow_two_of_testBit (Nat.lor y₁ y₂) fun j hj => ?_
  change (y₁ ||| y₂).testBit j = false
  have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  rw [Nat.testBit_or, Nat.testBit_lt_two_pow (lt_of_lt_of_le h₁ hpow),
    Nat.testBit_lt_two_pow (lt_of_lt_of_le h₂ hpow)]
  rfl

theorem lor_add_mul_two_pow {k y₁ y₂ c₁ c₂ : ℕ} (h₁ : y₁ < 2 ^ k) (h₂ : y₂ < 2 ^ k) :
    Nat.lor (y₁ + c₁ * 2 ^ k) (y₂ + c₂ * 2 ^ k) =
      Nat.lor y₁ y₂ + Nat.lor c₁ c₂ * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro j
  have h12 : Nat.lor y₁ y₂ < 2 ^ k := lor_lt_two_pow h₁ h₂
  change ((y₁ + c₁ * 2 ^ k) ||| (y₂ + c₂ * 2 ^ k)).testBit j = _
  rw [Nat.testBit_or, testBit_add_mul_two_pow h₁, testBit_add_mul_two_pow h₂,
    testBit_add_mul_two_pow h12]
  split_ifs
  · exact (Nat.testBit_or y₁ y₂ j).symm
  · exact (Nat.testBit_or c₁ c₂ (j - k)).symm

/-! ### 2. Quarter decomposition and collapsed core -/

def part00 (k : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.filter fun x => x < 2 ^ k

def part10 (k : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (B.filter fun x => 2 ^ k ≤ x ∧ x < 2 * 2 ^ k).image (· - 2 ^ k)

def part01 (k : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (B.filter fun x => 2 * 2 ^ k ≤ x ∧ x < 3 * 2 ^ k).image (· - 2 * 2 ^ k)

def part11 (k : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (B.filter fun x => 3 * 2 ^ k ≤ x ∧ x < 4 * 2 ^ k).image (· - 3 * 2 ^ k)

def collapsed (k : ℕ) (B : Finset ℕ) : Finset ℕ :=
  part00 k B ∪ (part11 k B).image (· + 2 ^ k)

theorem mem_part00 {k : ℕ} {B : Finset ℕ} {y : ℕ} :
    y ∈ part00 k B ↔ y ∈ B ∧ y < 2 ^ k := by
  simp [part00]

theorem mem_part10 {k : ℕ} {B : Finset ℕ} {y : ℕ} :
    y ∈ part10 k B ↔ y < 2 ^ k ∧ y + 2 ^ k ∈ B := by
  simp only [part10, mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hxB, hlo, hhi⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    rwa [Nat.sub_add_cancel hlo]
  · rintro ⟨hy, hB⟩
    exact ⟨y + 2 ^ k, ⟨hB, by omega, by omega⟩, by omega⟩

theorem mem_part01 {k : ℕ} {B : Finset ℕ} {y : ℕ} :
    y ∈ part01 k B ↔ y < 2 ^ k ∧ y + 2 * 2 ^ k ∈ B := by
  simp only [part01, mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hxB, hlo, hhi⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    rwa [Nat.sub_add_cancel hlo]
  · rintro ⟨hy, hB⟩
    exact ⟨y + 2 * 2 ^ k, ⟨hB, by omega, by omega⟩, by omega⟩

theorem mem_part11 {k : ℕ} {B : Finset ℕ} {y : ℕ} :
    y ∈ part11 k B ↔ y < 2 ^ k ∧ y + 3 * 2 ^ k ∈ B := by
  simp only [part11, mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hxB, hlo, hhi⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    rwa [Nat.sub_add_cancel hlo]
  · rintro ⟨hy, hB⟩
    exact ⟨y + 3 * 2 ^ k, ⟨hB, by omega, by omega⟩, by omega⟩

theorem mem_collapsed_lo {k : ℕ} {B : Finset ℕ} {y : ℕ} (hy : y < 2 ^ k) :
    y ∈ collapsed k B ↔ y ∈ B := by
  simp only [collapsed, mem_union, mem_part00, mem_image]
  constructor
  · rintro (⟨hB, -⟩ | ⟨z, -, hz⟩)
    · exact hB
    · omega
  · intro hB; exact Or.inl ⟨hB, hy⟩

theorem mem_collapsed_hi {k : ℕ} {B : Finset ℕ} {y : ℕ} (hy : y < 2 ^ k) :
    y + 2 ^ k ∈ collapsed k B ↔ y + 3 * 2 ^ k ∈ B := by
  simp only [collapsed, mem_union, mem_part00, mem_image, mem_part11]
  constructor
  · rintro (⟨-, hlt⟩ | ⟨z, ⟨-, hB⟩, hz⟩)
    · omega
    · have : z = y := by omega
      rwa [← this]
  · intro hB; exact Or.inr ⟨y, ⟨hy, hB⟩, rfl⟩

theorem part10_lt {k : ℕ} {B : Finset ℕ} {y : ℕ} (hy : y ∈ part10 k B) : y < 2 ^ k :=
  (mem_part10.1 hy).1

theorem part01_lt {k : ℕ} {B : Finset ℕ} {y : ℕ} (hy : y ∈ part01 k B) : y < 2 ^ k :=
  (mem_part01.1 hy).1

theorem collapsed_lt {k : ℕ} {B : Finset ℕ} {z : ℕ} (hz : z ∈ collapsed k B) :
    z < 2 ^ (k + 1) := by
  simp only [collapsed, mem_union, mem_part00, mem_image, mem_part11] at hz
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, mul_comm]
  rcases hz with ⟨-, hlt⟩ | ⟨y, ⟨hlt, -⟩, rfl⟩ <;> omega

/-! ### 3. Share decomposition across the four quarters -/

theorem sum_pairCollapse {k : ℕ} {B : Finset ℕ} (hB : ∀ x ∈ B, x < 2 ^ (k + 2))
    {shFull shSlice shH : ℕ → ℤ}
    (h00 : ∀ y < 2 ^ k, shFull y = shH y)
    (h10 : ∀ y < 2 ^ k, shFull (y + 2 ^ k) = shSlice y)
    (h01 : ∀ y < 2 ^ k, shFull (y + 2 * 2 ^ k) = shSlice y)
    (h11 : ∀ y < 2 ^ k, shFull (y + 3 * 2 ^ k) = shH (y + 2 ^ k)) :
    ∑ x ∈ B, shFull x =
      (∑ z ∈ collapsed k B, shH z) +
        (∑ y ∈ part10 k B, shSlice y) +
        (∑ y ∈ part01 k B, shSlice y) := by
  set F00 := B.filter fun x => x < 2 ^ k
  set F10 := B.filter fun x => 2 ^ k ≤ x ∧ x < 2 * 2 ^ k
  set F01 := B.filter fun x => 2 * 2 ^ k ≤ x ∧ x < 3 * 2 ^ k
  set F11 := B.filter fun x => 3 * 2 ^ k ≤ x ∧ x < 4 * 2 ^ k
  have hBunion : B = ((F00 ∪ F11) ∪ F10) ∪ F01 := by
    ext x
    simp only [F00, F10, F01, F11, mem_union, mem_filter]
    constructor
    · intro hx
      have hlt : x < 4 * 2 ^ k := by
        have := hB x hx
        have hp : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add]; ring
        omega
      by_cases h1 : x < 2 ^ k
      · exact Or.inl (Or.inl (Or.inl ⟨hx, h1⟩))
      · by_cases h2 : x < 2 * 2 ^ k
        · exact Or.inl (Or.inr ⟨hx, by omega, h2⟩)
        · by_cases h3 : x < 3 * 2 ^ k
          · exact Or.inr ⟨hx, by omega, h3⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hx, by omega, hlt⟩))
    · rintro (((⟨hx, -⟩ | ⟨hx, -⟩) | ⟨hx, -⟩) | ⟨hx, -⟩) <;> exact hx
  have hd00_11 : Disjoint F00 F11 := by
    rw [disjoint_left]; intro x h1 h2; simp only [F00, F11, mem_filter] at h1 h2; omega
  have hd011_10 : Disjoint (F00 ∪ F11) F10 := by
    rw [disjoint_left]; intro x h1 h2
    simp only [F00, F11, F10, mem_union, mem_filter] at h1 h2; omega
  have hd_01 : Disjoint ((F00 ∪ F11) ∪ F10) F01 := by
    rw [disjoint_left]; intro x h1 h2
    simp only [F00, F11, F10, F01, mem_union, mem_filter] at h1 h2; omega
  have hsumB : ∑ x ∈ B, shFull x =
      (∑ x ∈ F00, shFull x) + (∑ x ∈ F11, shFull x) +
        (∑ x ∈ F10, shFull x) + (∑ x ∈ F01, shFull x) := by
    conv_lhs => rw [hBunion]
    rw [sum_union hd_01, sum_union hd011_10, sum_union hd00_11]
  have hs00 : ∑ x ∈ F00, shFull x = ∑ z ∈ part00 k B, shH z :=
    sum_congr rfl fun x hx => h00 x (mem_filter.1 hx).2
  have hs10 : ∑ x ∈ F10, shFull x = ∑ y ∈ part10 k B, shSlice y := by
    unfold part10
    rw [sum_image]
    · refine sum_congr rfl fun x hx => ?_
      have hxb := (mem_filter.1 hx).2
      have hsub : x - 2 ^ k + 2 ^ k = x := Nat.sub_add_cancel hxb.1
      rw [← h10 (x - 2 ^ k) (by omega), hsub]
    · intro a ha b hb hab
      have ha' := (mem_filter.1 ha).2
      have hb' := (mem_filter.1 hb).2
      dsimp only at hab
      omega
  have hs01 : ∑ x ∈ F01, shFull x = ∑ y ∈ part01 k B, shSlice y := by
    unfold part01
    rw [sum_image]
    · refine sum_congr rfl fun x hx => ?_
      have hxb := (mem_filter.1 hx).2
      have hsub : x - 2 * 2 ^ k + 2 * 2 ^ k = x := Nat.sub_add_cancel hxb.1
      rw [← h01 (x - 2 * 2 ^ k) (by omega), hsub]
    · intro a ha b hb hab
      have ha' := (mem_filter.1 ha).2
      have hb' := (mem_filter.1 hb).2
      dsimp only at hab
      omega
  have hs11 : ∑ x ∈ F11, shFull x = ∑ z ∈ (part11 k B).image (· + 2 ^ k), shH z := by
    rw [sum_image fun a _ b _ hab => by omega]
    unfold part11
    rw [sum_image]
    · refine sum_congr rfl fun x hx => ?_
      have hxb := (mem_filter.1 hx).2
      have hsub : x - 3 * 2 ^ k + 3 * 2 ^ k = x := Nat.sub_add_cancel hxb.1
      rw [← h11 (x - 3 * 2 ^ k) (by omega), hsub]
    · intro a ha b hb hab
      have ha' := (mem_filter.1 ha).2
      have hb' := (mem_filter.1 hb).2
      dsimp only at hab
      omega
  have hdC : Disjoint (part00 k B) ((part11 k B).image (· + 2 ^ k)) := by
    rw [disjoint_left]; intro z h1 h2
    simp only [mem_part00, mem_image, mem_part11] at h1 h2
    obtain ⟨y, -, rfl⟩ := h2
    omega
  rw [hsumB, hs00, hs11, hs10, hs01, collapsed, sum_union hdC]

/-! ### 4. Closure and cross-closure properties -/

theorem part10_lor_closed {k : ℕ} {B : Finset ℕ}
    (huc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) :
    ∀ a ∈ part10 k B, ∀ b ∈ part10 k B, Nat.lor a b ∈ part10 k B := by
  intro a ha b hb
  obtain ⟨ha_lt, haB⟩ := mem_part10.1 ha
  obtain ⟨hb_lt, hbB⟩ := mem_part10.1 hb
  refine mem_part10.2 ⟨lor_lt_two_pow ha_lt hb_lt, ?_⟩
  have := huc (a + 1 * 2 ^ k) (by simpa using haB) (b + 1 * 2 ^ k) (by simpa using hbB)
  rw [lor_add_mul_two_pow ha_lt hb_lt] at this
  simpa using this

theorem part01_lor_closed {k : ℕ} {B : Finset ℕ}
    (huc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) :
    ∀ a ∈ part01 k B, ∀ b ∈ part01 k B, Nat.lor a b ∈ part01 k B := by
  intro a ha b hb
  obtain ⟨ha_lt, haB⟩ := mem_part01.1 ha
  obtain ⟨hb_lt, hbB⟩ := mem_part01.1 hb
  refine mem_part01.2 ⟨lor_lt_two_pow ha_lt hb_lt, ?_⟩
  have := huc (a + 2 * 2 ^ k) haB (b + 2 * 2 ^ k) hbB
  rw [lor_add_mul_two_pow ha_lt hb_lt] at this
  simpa using this

theorem collapsed_lor_closed {k : ℕ} {B : Finset ℕ}
    (huc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) :
    ∀ a ∈ collapsed k B, ∀ b ∈ collapsed k B, Nat.lor a b ∈ collapsed k B := by
  intro a ha b hb
  simp only [collapsed, mem_union, mem_part00, mem_image, mem_part11] at ha hb
  rcases ha with ⟨haB, ha_lt⟩ | ⟨y₁, ⟨hy₁, hB₁⟩, rfl⟩
  · rcases hb with ⟨hbB, hb_lt⟩ | ⟨y₂, ⟨hy₂, hB₂⟩, rfl⟩
    · exact (mem_collapsed_lo (lor_lt_two_pow ha_lt hb_lt)).2 (huc a haB b hbB)
    · have h1 : Nat.lor a (y₂ + 2 ^ k) = Nat.lor a y₂ + 2 ^ k := by
        simpa using lor_add_mul_two_pow (k := k) (c₁ := 0) (c₂ := 1) ha_lt hy₂
      rw [h1, mem_collapsed_hi (lor_lt_two_pow ha_lt hy₂)]
      have := huc (a + 0 * 2 ^ k) (by simpa using haB) (y₂ + 3 * 2 ^ k) hB₂
      rw [lor_add_mul_two_pow ha_lt hy₂] at this
      simpa using this
  · rcases hb with ⟨hbB, hb_lt⟩ | ⟨y₂, ⟨hy₂, hB₂⟩, rfl⟩
    · have h1 : Nat.lor (y₁ + 2 ^ k) b = Nat.lor y₁ b + 2 ^ k := by
        simpa using lor_add_mul_two_pow (k := k) (c₁ := 1) (c₂ := 0) hy₁ hb_lt
      rw [h1, mem_collapsed_hi (lor_lt_two_pow hy₁ hb_lt)]
      have := huc (y₁ + 3 * 2 ^ k) hB₁ (b + 0 * 2 ^ k) (by simpa using hbB)
      rw [lor_add_mul_two_pow hy₁ hb_lt] at this
      simpa using this
    · have h1 : Nat.lor (y₁ + 2 ^ k) (y₂ + 2 ^ k) = Nat.lor y₁ y₂ + 2 ^ k := by
        simpa using lor_add_mul_two_pow (k := k) (c₁ := 1) (c₂ := 1) hy₁ hy₂
      rw [h1, mem_collapsed_hi (lor_lt_two_pow hy₁ hy₂)]
      have := huc (y₁ + 3 * 2 ^ k) hB₁ (y₂ + 3 * 2 ^ k) hB₂
      rw [lor_add_mul_two_pow hy₁ hy₂] at this
      simpa using this

theorem part10_closed_with {k a : ℕ} {B : Finset ℕ} (ha : a < 2 ^ k)
    (hB : ∀ x ∈ B, Nat.lor x a ∈ B) :
    ∀ y ∈ part10 k B, Nat.lor y a ∈ part10 k B := by
  intro y hy
  obtain ⟨hy_lt, hyB⟩ := mem_part10.1 hy
  refine mem_part10.2 ⟨lor_lt_two_pow hy_lt ha, ?_⟩
  have := hB (y + 1 * 2 ^ k) (by simpa using hyB)
  have h0 : a = a + 0 * 2 ^ k := by simp
  rw [h0, lor_add_mul_two_pow hy_lt ha] at this
  simpa using this

theorem part01_closed_with {k a : ℕ} {B : Finset ℕ} (ha : a < 2 ^ k)
    (hB : ∀ x ∈ B, Nat.lor x a ∈ B) :
    ∀ y ∈ part01 k B, Nat.lor y a ∈ part01 k B := by
  intro y hy
  obtain ⟨hy_lt, hyB⟩ := mem_part01.1 hy
  refine mem_part01.2 ⟨lor_lt_two_pow hy_lt ha, ?_⟩
  have := hB (y + 2 * 2 ^ k) hyB
  have h0 : a = a + 0 * 2 ^ k := by simp
  rw [h0, lor_add_mul_two_pow hy_lt ha] at this
  simpa using this

theorem collapsed_closed_with_lo {k a : ℕ} {B : Finset ℕ} (ha : a < 2 ^ k)
    (hB : ∀ x ∈ B, Nat.lor x a ∈ B) :
    ∀ z ∈ collapsed k B, Nat.lor z a ∈ collapsed k B := by
  intro z hz
  simp only [collapsed, mem_union, mem_part00, mem_image, mem_part11] at hz
  rcases hz with ⟨hzB, hz_lt⟩ | ⟨y, ⟨hy_lt, hyB⟩, rfl⟩
  · exact (mem_collapsed_lo (lor_lt_two_pow hz_lt ha)).2 (hB z hzB)
  · have h1 : Nat.lor (y + 2 ^ k) a = Nat.lor y a + 2 ^ k := by
      simpa using lor_add_mul_two_pow (k := k) (c₁ := 1) (c₂ := 0) hy_lt ha
    rw [h1, mem_collapsed_hi (lor_lt_two_pow hy_lt ha)]
    have := hB (y + 3 * 2 ^ k) hyB
    have h0 : a = a + 0 * 2 ^ k := by simp
    rw [h0, lor_add_mul_two_pow hy_lt ha] at this
    simpa using this

theorem collapsed_closed_with_hi {k a₀ : ℕ} {B : Finset ℕ} (ha₀ : a₀ < 2 ^ k)
    (hB : ∀ x ∈ B, Nat.lor x (a₀ + 3 * 2 ^ k) ∈ B) :
    ∀ z ∈ collapsed k B, Nat.lor z (a₀ + 2 ^ k) ∈ collapsed k B := by
  intro z hz
  simp only [collapsed, mem_union, mem_part00, mem_image, mem_part11] at hz
  rcases hz with ⟨hzB, hz_lt⟩ | ⟨y, ⟨hy_lt, hyB⟩, rfl⟩
  · have h1 : Nat.lor z (a₀ + 2 ^ k) = Nat.lor z a₀ + 2 ^ k := by
      simpa using lor_add_mul_two_pow (k := k) (c₁ := 0) (c₂ := 1) hz_lt ha₀
    rw [h1, mem_collapsed_hi (lor_lt_two_pow hz_lt ha₀)]
    have := hB (z + 0 * 2 ^ k) (by simpa using hzB)
    rw [lor_add_mul_two_pow hz_lt ha₀] at this
    simpa using this
  · have h1 : Nat.lor (y + 2 ^ k) (a₀ + 2 ^ k) = Nat.lor y a₀ + 2 ^ k := by
      simpa using lor_add_mul_two_pow (k := k) (c₁ := 1) (c₂ := 1) hy_lt ha₀
    rw [h1, mem_collapsed_hi (lor_lt_two_pow hy_lt ha₀)]
    have := hB (y + 3 * 2 ^ k) hyB
    rw [lor_add_mul_two_pow hy_lt ha₀] at this
    simpa using this

theorem notMem_collapsed_of_zero_part10 {k y : ℕ} {B : Finset ℕ}
    (huc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h0 : 0 ∈ part10 k B)
    (hy : y < 2 ^ k) (hnot : y ∉ part10 k B) : y ∉ collapsed k B := by
  intro hyC
  have hyB : y ∈ B := (mem_collapsed_lo hy).1 hyC
  have h0B : 0 + 2 ^ k ∈ B := (mem_part10.1 h0).2
  have hu := huc (y + 0 * 2 ^ k) (by simpa using hyB) (0 + 1 * 2 ^ k) (by simpa using h0B)
  rw [lor_add_mul_two_pow hy (Nat.two_pow_pos k)] at hu
  have hy0 : Nat.lor y 0 = y := by
    apply Nat.eq_of_testBit_eq; intro j
    change (y ||| 0).testBit j = y.testBit j; simp
  rw [hy0] at hu
  exact hnot (mem_part10.2 ⟨hy, by simpa using hu⟩)

theorem notMem_collapsed_of_zero_part01 {k y : ℕ} {B : Finset ℕ}
    (huc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h0 : 0 ∈ part01 k B)
    (hy : y < 2 ^ k) (hnot : y ∉ part01 k B) : y ∉ collapsed k B := by
  intro hyC
  have hyB : y ∈ B := (mem_collapsed_lo hy).1 hyC
  have h0B : 0 + 2 * 2 ^ k ∈ B := (mem_part01.1 h0).2
  have hu := huc (y + 0 * 2 ^ k) (by simpa using hyB) (0 + 2 * 2 ^ k) h0B
  rw [lor_add_mul_two_pow hy (Nat.two_pow_pos k)] at hu
  have hy0 : Nat.lor y 0 = y := by
    apply Nat.eq_of_testBit_eq; intro j
    change (y ||| 0).testBit j = y.testBit j; simp
  rw [hy0] at hu
  exact hnot (mem_part01.2 ⟨hy, by simpa using hu⟩)

theorem mem_collapsed_of_part10_hi {k y a₀ : ℕ} {B : Finset ℕ}
    (ha₀ : a₀ < 2 ^ k) (hB : ∀ x ∈ B, Nat.lor x (a₀ + 3 * 2 ^ k) ∈ B)
    (hy : y ∈ part10 k B) : Nat.lor y a₀ + 2 ^ k ∈ collapsed k B := by
  obtain ⟨hy_lt, hyB⟩ := mem_part10.1 hy
  rw [mem_collapsed_hi (lor_lt_two_pow hy_lt ha₀)]
  have := hB (y + 1 * 2 ^ k) (by simpa using hyB)
  rw [lor_add_mul_two_pow hy_lt ha₀] at this
  have h13 : Nat.lor 1 3 = 3 := rfl
  rw [h13] at this
  exact this

theorem mem_collapsed_of_part01_hi {k y a₀ : ℕ} {B : Finset ℕ}
    (ha₀ : a₀ < 2 ^ k) (hB : ∀ x ∈ B, Nat.lor x (a₀ + 3 * 2 ^ k) ∈ B)
    (hy : y ∈ part01 k B) : Nat.lor y a₀ + 2 ^ k ∈ collapsed k B := by
  obtain ⟨hy_lt, hyB⟩ := mem_part01.1 hy
  rw [mem_collapsed_hi (lor_lt_two_pow hy_lt ha₀)]
  have := hB (y + 2 * 2 ^ k) hyB
  rw [lor_add_mul_two_pow hy_lt ha₀] at this
  have h23 : Nat.lor 2 3 = 3 := rfl
  rw [h23] at this
  exact this

theorem mem_collapsed_of_both {k y : ℕ} {B : Finset ℕ}
    (huc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h10 : y ∈ part10 k B) (h01 : y ∈ part01 k B) :
    y + 2 ^ k ∈ collapsed k B := by
  obtain ⟨hy_lt, hy10⟩ := mem_part10.1 h10
  obtain ⟨-, hy01⟩ := mem_part01.1 h01
  rw [mem_collapsed_hi hy_lt]
  have := huc (y + 1 * 2 ^ k) (by simpa using hy10) (y + 2 * 2 ^ k) hy01
  rw [lor_add_mul_two_pow hy_lt hy_lt, lor_self_nat] at this
  have h12 : Nat.lor 1 2 = 3 := rfl
  rw [h12] at this
  exact this

theorem collapsed_nonempty_of_hi {k a₀ : ℕ} {B : Finset ℕ}
    (hB : ∀ x ∈ B, x < 2 ^ (k + 2)) (hne : B.Nonempty)
    (ha₀ : a₀ < 2 ^ k) (hA : ∀ x ∈ B, Nat.lor x (a₀ + 3 * 2 ^ k) ∈ B) :
    (collapsed k B).Nonempty := by
  obtain ⟨x, hxB⟩ := hne
  have hlt : x < 4 * 2 ^ k := by
    have := hB x hxB
    have hp : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add]; ring
    omega
  set y := x % 2 ^ k
  set c := x / 2 ^ k
  have hy_lt : y < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
  have hx_eq : x = y + c * 2 ^ k := by
    have hdm := Nat.div_add_mod x (2 ^ k)
    change 2 ^ k * c + y = x at hdm
    rw [mul_comm, add_comm] at hdm
    exact hdm.symm
  have hc_lt : c < 4 := Nat.div_lt_of_lt_mul (by omega : x < 2 ^ k * 4)
  have hu := hA x hxB
  rw [hx_eq, lor_add_mul_two_pow hy_lt ha₀] at hu
  have hc3 : Nat.lor c 3 = 3 := by
    revert hc_lt
    generalize c = c'
    intro h
    rcases (show c' = 0 ∨ c' = 1 ∨ c' = 2 ∨ c' = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  rw [hc3] at hu
  exact ⟨Nat.lor y a₀ + 2 ^ k, (mem_collapsed_hi (lor_lt_two_pow hy_lt ha₀)).2 hu⟩

/-! ### 5. Six-bit top-three rotation `(3, 4, 5) ↦ (4, 5, 3)` for double collapse -/

/-- Permute bits `(0, 1, 2, 3, 4, 5) ↦ (0, 1, 2, 4, 5, 3)` on 6-bit masks. -/
def rotTop3 (x : ℕ) : ℕ :=
  (x % 8) + ((x / 32) % 2) * 8 + ((x / 8) % 4) * 16

theorem rotTop3_lt {x : ℕ} : rotTop3 x < 64 := by
  unfold rotTop3; omega

theorem testBit_rotTop3 (x j : ℕ) :
    (rotTop3 x).testBit j =
      if j < 3 then x.testBit j
      else if j = 3 then x.testBit 5
      else if j = 4 then x.testBit 3
      else if j = 5 then x.testBit 4
      else false := by
  have hlo : x % 8 < 2 ^ 3 := by omega
  have hmid : (x % 8) + ((x / 32) % 2) * 2 ^ 3 < 2 ^ 4 := by omega
  have hrot : rotTop3 x = ((x % 8) + ((x / 32) % 2) * 2 ^ 3) + ((x / 8) % 4) * 2 ^ 4 := by
    unfold rotTop3; ring
  rw [hrot, testBit_add_mul_two_pow hmid]
  by_cases hj4 : j < 4
  · simp only [hj4, ↓reduceIte]
    rw [testBit_add_mul_two_pow hlo]
    by_cases hj3 : j < 3
    · simp only [hj3, ↓reduceIte]
      change (x % 2 ^ 3).testBit j = x.testBit j
      rw [Nat.testBit_mod_two_pow]; simp [hj3]
    · have hj3eq : j = 3 := by omega
      subst hj3eq
      simp only [show ¬ (3 < 3) by omega, ↓reduceIte, Nat.sub_self]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      simp
  · simp only [hj4, ↓reduceIte]
    have hnot3 : ¬ j < 3 := by omega
    have hne3 : j ≠ 3 := by omega
    simp only [hnot3, hne3, ↓reduceIte]
    by_cases hj4eq : j = 4
    · subst hj4eq; simp only [↓reduceIte, Nat.sub_self]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have : (x / 8 % 4) % 2 = (x / 8) % 2 := by omega
      simp [this]
    · simp only [hj4eq, ↓reduceIte]
      by_cases hj5eq : j = 5
      · subst hj5eq; simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have : (x / 8 % 4) / 2 % 2 = (x / 16) % 2 := by omega
        simp [this]
      · simp only [hj5eq, ↓reduceIte]
        have hlt4 : (x / 8) % 4 < 2 ^ (j - 4) := by
          have hge2 : 2 ≤ j - 4 := by omega
          have hpow : 4 ≤ 2 ^ (j - 4) := by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) hge2
            simpa using this
          omega
        exact Nat.testBit_lt_two_pow hlt4

theorem rotTop3_inj {x y : ℕ} (hx : x < 64) (hy : y < 64) (h : rotTop3 x = rotTop3 y) :
    x = y := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj3 : j < 3
  · have := congrArg (fun n => n.testBit j) h
    simpa [testBit_rotTop3, hj3] using this
  · by_cases hj3eq : j = 3
    · subst hj3eq
      have := congrArg (fun n => n.testBit 4) h
      simpa [testBit_rotTop3] using this
    · by_cases hj4eq : j = 4
      · subst hj4eq
        have := congrArg (fun n => n.testBit 5) h
        simpa [testBit_rotTop3] using this
      · by_cases hj5eq : j = 5
        · subst hj5eq
          have := congrArg (fun n => n.testBit 3) h
          simpa [testBit_rotTop3] using this
        · have hj6 : 6 ≤ j := by omega
          have hpow : 64 ≤ 2 ^ j := by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) hj6
            simpa using this
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hpow),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hpow)]

theorem rotTop3_lor (x y : ℕ) :
    rotTop3 (Nat.lor x y) = Nat.lor (rotTop3 x) (rotTop3 y) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_rotTop3]
  change _ = (rotTop3 x ||| rotTop3 y).testBit j
  rw [Nat.testBit_or, testBit_rotTop3, testBit_rotTop3]
  split_ifs <;> first | exact Nat.testBit_lor x y _ | rfl

end Poonen

end FranklHeightSix
