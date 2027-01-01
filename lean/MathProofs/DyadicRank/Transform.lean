import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A radix-2 transform over any commutative ring, with a charge per
butterfly, and the negacyclic convolution it computes. A root `ζ` with
`ζ^(2^m) = -1` gives orthogonal powers of length `2^(m+1)`, so no
division by the length is needed beyond a supplied inverse. -/
namespace DyadicRank.Transform
open Finset
variable {R : Type*} [CommRing R]

/-- The transform of the first `n` entries of `x` at the root `ζ`. -/
def dft (n : ℕ) (ζ : R) (x : ℕ → R) (k : ℕ) : R := ∑ j ∈ range n, x j * ζ ^ (j * k)

/-- The transform of length `2^m` at the root `ω^s`. The butterfly `bf e u v`
returns `(u + ω^e v, u - ω^e v)` and its charge. The two halves use the
root `ω^(2s)`. -/
def fft (bf : ℕ → R → R → (R × R) × ℕ) : ℕ → ℕ → (ℕ → R) → (ℕ → R) × ℕ
  | _, 0, x => (x, 0)
  | s, m+1, x =>
    let E := fft bf (2*s) m (fun j => x (2*j))
    let O := fft bf (2*s) m (fun j => x (2*j+1))
    (fun k => if k < 2^m then (bf (s*k) (E.1 k) (O.1 k)).1.1
      else (bf (s*(k - 2^m)) (E.1 (k - 2^m)) (O.1 (k - 2^m))).1.2,
     E.2 + O.2 + ∑ k ∈ range (2^m), (bf (s*k) (E.1 k) (O.1 k)).2)

theorem dft_split (n : ℕ) (ζ : R) (x : ℕ → R) (k : ℕ) :
    dft (2*n) ζ x k = dft n (ζ^2) (fun j => x (2*j)) k + ζ^k * dft n (ζ^2) (fun j => x (2*j+1)) k := by
  unfold dft
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      sum_range_succ, mul_add]
    have e₁ : ζ ^ ((2*n) * k) = (ζ^2) ^ (n * k) := by rw [← pow_mul]; ring_nf
    have e₂ : ζ ^ ((2*n+1) * k) = ζ^k * (ζ^2) ^ (n * k) := by rw [← pow_mul, ← pow_add]; ring_nf
    rw [e₁, e₂]
    ring

/-- The butterflies compute the transform when `ζ^(2^(m-1)) = -1`. -/
theorem fft_spec (bf : ℕ → R → R → (R × R) × ℕ) (ω : R)
    (hbf : ∀ e u v, (bf e u v).1 = (u + ω^e * v, u - ω^e * v)) :
    ∀ (m s : ℕ) (x : ℕ → R), (m = 0 ∨ (ω^s) ^ (2^(m-1)) = -1) →
      ∀ k < 2^m, (fft bf s m x).1 k = dft (2^m) (ω^s) x k := by
  intro m
  induction m with
  | zero =>
    intro s x _ k hk
    obtain rfl : k = 0 := by simpa using hk
    simp [fft, dft]
  | succ m ih =>
    intro s x hs k hk
    have hneg : (ω^s) ^ (2^m) = -1 := by simpa using hs
    have hsub : m = 0 ∨ (ω^(2*s)) ^ (2^(m-1)) = -1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Or.inl rfl
      · right
        rw [pow_mul', ← pow_mul, ← pow_succ', Nat.sub_add_cancel hm]
        exact hneg
    have hsq : ω^(2*s) = (ω^s)^2 := by rw [pow_mul']
    have hE := ih (2*s) (fun j => x (2*j)) hsub
    have hO := ih (2*s) (fun j => x (2*j+1)) hsub
    rw [pow_succ, mul_comm (2^m) 2, dft_split]
    simp only [fft]
    split
    next hl =>
      rw [hbf, hE k hl, hO k hl, hsq, pow_mul]
    next hl =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2^m := ⟨k - 2^m, by omega⟩
      have hk' : k' < 2^m := by rw [pow_succ] at hk; omega
      simp only [Nat.add_sub_cancel]
      rw [hbf, hE _ hk', hO _ hk', hsq]
      have hp : ((ω^s)^2) ^ 2^m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hneg]; norm_num
      have hd : ∀ y : ℕ → R, dft (2^m) ((ω^s)^2) y (k' + 2^m) = dft (2^m) ((ω^s)^2) y k' := by
        intro y
        unfold dft
        refine sum_congr rfl fun j _ => ?_
        rw [mul_add, pow_add, pow_mul' ((ω^s)^2) j (2^m), hp, one_pow, mul_one]
      rw [hd, hd, pow_add, hneg, pow_mul]
      dsimp only
      ring

omit [CommRing R] in
theorem fft_cost (bf : ℕ → R → R → (R × R) × ℕ) (c : ℕ) (hc : ∀ e u v, (bf e u v).2 ≤ c) :
    ∀ (m s : ℕ) (x : ℕ → R), 2 * (fft bf s m x).2 ≤ m * 2^m * c := by
  intro m
  induction m with
  | zero => intro s x; simp [fft]
  | succ m ih =>
    intro s x
    have hE := ih (2*s) (fun j => x (2*j))
    have hO := ih (2*s) (fun j => x (2*j+1))
    have hB : ∑ k ∈ range (2^m), (bf (s*k) ((fft bf (2*s) m (fun j => x (2*j))).1 k)
        ((fft bf (2*s) m (fun j => x (2*j+1))).1 k)).2 ≤ 2^m * c := by
      calc _ ≤ ∑ _k ∈ range (2^m), c := sum_le_sum fun k _ => hc _ _ _
        _ = 2^m * c := by rw [sum_const_nat (fun _ _ => rfl), card_range]
    simp only [fft]
    have e : (m+1) * 2^(m+1) * c = 2 * (m * 2^m * c) + 2 * (2^m * c) := by ring
    rw [e]
    omega

/-- Powers of a root of order `2^(m+1)` sum to zero off multiples of the order. -/
theorem sum_pow_eq_zero : ∀ (m : ℕ) (ζ : R), ζ ^ (2^m) = -1 → ∀ t : ℕ, ¬ 2^(m+1) ∣ t →
    ∑ k ∈ range (2^(m+1)), (ζ^t)^k = 0 := by
  intro m
  induction m with
  | zero =>
    intro ζ hζ t ht
    simp only [pow_zero, pow_one] at hζ
    have hodd : Odd t := Nat.odd_iff.mpr (by omega)
    simp [sum_range_succ, hζ, hodd.neg_one_pow]
  | succ m ih =>
    intro ζ hζ t ht
    have hsplit : ∀ y : R, ∑ k ∈ range (2^(m+2)), y^k =
        (∑ k ∈ range (2^(m+1)), y^k) * (1 + y^(2^(m+1))) := by
      intro y
      rw [show 2^(m+2) = 2^(m+1) + 2^(m+1) by ring, sum_range_add, mul_add, mul_one, sum_mul]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [pow_add, mul_comm]
    rw [hsplit]
    rcases Nat.even_or_odd t with ⟨u, rfl⟩ | hodd
    · have hu : ¬ 2^(m+1) ∣ u := by
        rintro ⟨v, rfl⟩
        exact ht ⟨v, by ring⟩
      have h₂ : (ζ^2) ^ (2^m) = -1 := by rw [← pow_mul, ← pow_succ', hζ]
      have := ih (ζ^2) h₂ u hu
      rw [show ζ^(u+u) = (ζ^2)^u by rw [← pow_mul]; ring_nf, this, zero_mul]
    · have : (ζ^t) ^ (2^(m+1)) = -1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ, hodd.neg_one_pow]
      rw [this, add_neg_cancel, mul_zero]

/-- The cyclic convolution of the first `n` entries. -/
def cconv (n : ℕ) (a b : ℕ → R) (j : ℕ) : R :=
  ∑ i ∈ range n, ∑ i' ∈ range n, if (i + i') % n = j then a i * b i' else 0

/-- The negacyclic convolution: products whose indices wrap past `n` change sign. -/
def nconv (n : ℕ) (a b : ℕ → R) (j : ℕ) : R :=
  ∑ i ∈ range n, ∑ i' ∈ range n,
    if i + i' = j then a i * b i' else if i + i' = j + n then -(a i * b i') else 0

/-- The inverse transform at `ζ^(2^(m+1)-1)` of the pointwise product is `2^(m+1)`
times the cyclic convolution. -/
theorem dft_mul (m : ℕ) (ζ : R) (hζ : ζ ^ (2^m) = -1) (a b : ℕ → R) (j : ℕ) (hj : j < 2^(m+1)) :
    dft (2^(m+1)) (ζ ^ (2^(m+1)-1)) (fun k => dft (2^(m+1)) ζ a k * dft (2^(m+1)) ζ b k) j =
      ((2^(m+1) : ℕ) : R) * cconv (2^(m+1)) a b j := by
  set n := 2^(m+1) with hn
  have hn0 : 0 < n := by positivity
  have hone : ζ ^ n = 1 := by rw [hn, pow_succ, pow_mul, hζ]; norm_num
  have horth : ∀ t : ℕ, ∑ k ∈ range n, (ζ^t)^k = if n ∣ t then (n : R) else 0 := by
    intro t
    split
    next h =>
      obtain ⟨v, rfl⟩ := h
      simp [pow_mul, hone]
    next h => exact sum_pow_eq_zero m ζ hζ t h
  unfold dft cconv
  beta_reduce
  have e : ∀ k, (∑ i ∈ range n, a i * ζ ^ (i * k)) * (∑ i' ∈ range n, b i' * ζ ^ (i' * k)) *
      (ζ ^ (n - 1)) ^ (k * j) =
        ∑ i ∈ range n, ∑ i' ∈ range n, a i * b i' * (ζ ^ (i + i' + (n-1) * j)) ^ k := by
    intro k
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i' _ => ?_
    rw [← pow_mul, ← pow_mul]
    calc _ = a i * b i' * (ζ ^ (i * k) * ζ ^ (i' * k) * ζ ^ ((n - 1) * (k * j))) := by ring
      _ = _ := by rw [← pow_add, ← pow_add]; ring_nf
  rw [sum_congr rfl fun k _ => e k, sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i' _ => ?_
  rw [← mul_sum, horth]
  have hd : n ∣ i + i' + (n-1) * j ↔ (i + i') % n = j := by
    have hnj : (n - 1) * j + j = n * j := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn0]
    constructor
    · rintro ⟨c, hc⟩
      have h₁ : (i + i' + n * j) % n = (i + i') % n := Nat.add_mul_mod_self_left _ _ _
      rw [show i + i' + n * j = n * c + j by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at h₁
      exact h₁.symm
    · intro h
      have h₁ := Nat.div_add_mod (i + i') n
      rw [h] at h₁
      exact ⟨(i + i') / n + j, by rw [mul_add]; omega⟩
  split
  · next h =>
    rw [ite_eq_left (hd.mp h)]
    ring
  · next h =>
    rw [ite_eq_right (fun h' => h (hd.mpr h')), mul_zero, mul_zero]

/-- Weighting by powers of `θ` with `θ^n = -1` turns the cyclic convolution
into `θ^j` times the negacyclic one. -/
theorem cconv_twist (n : ℕ) (θ : R) (hθ : θ ^ n = -1) (a b : ℕ → R) (j : ℕ) (hj : j < n) :
    cconv n (fun i => θ^i * a i) (fun i => θ^i * b i) j = θ^j * nconv n a b j := by
  unfold cconv nconv
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i' hi' => ?_
  rw [mem_range] at hi hi'
  by_cases h₁ : i + i' = j
  · rw [ite_eq_left (by rw [h₁, Nat.mod_eq_of_lt hj]), ite_eq_left h₁, ← h₁, pow_add]
    ring
  · by_cases h₂ : i + i' = j + n
    · rw [ite_eq_left (by rw [h₂, Nat.add_mod_right, Nat.mod_eq_of_lt hj]), ite_eq_right h₁,
        ite_eq_left h₂, show θ^i * a i * (θ^i' * b i') = θ^(i+i') * (a i * b i') by rw [pow_add]; ring,
        h₂, pow_add, hθ]
      ring
    · have : (i + i') % n ≠ j := by
        intro h
        rcases Nat.lt_or_ge (i + i') n with h₃ | h₃
        · rw [Nat.mod_eq_of_lt h₃] at h
          exact h₁ h
        · rw [Nat.mod_eq_sub_mod h₃, Nat.mod_eq_of_lt (by omega)] at h
          exact h₂ (by omega)
      rw [ite_eq_right this, ite_eq_right h₁, ite_eq_right h₂, mul_zero]

/-- The negacyclic convolution from two forward transforms at `θ^2`, one inverse
transform and a final scaling by an inverse of `θ^j·2^(m+1)`. -/
theorem nconv_eq (m : ℕ) (θ : R) (hθ : θ ^ (2^(m+1)) = -1) (a b : ℕ → R) (j : ℕ)
    (hj : j < 2^(m+1)) (ρ : R) (hρ : ρ * (θ^j * (2^(m+1) : ℕ)) = 1) :
    ρ * dft (2^(m+1)) ((θ^2) ^ (2^(m+1)-1))
        (fun k => dft (2^(m+1)) (θ^2) (fun i => θ^i * a i) k *
          dft (2^(m+1)) (θ^2) (fun i => θ^i * b i) k) j =
      nconv (2^(m+1)) a b j := by
  have h₂ : (θ^2) ^ (2^m) = -1 := by rw [← pow_mul, ← pow_succ', hθ]
  rw [dft_mul m (θ^2) h₂ _ _ j hj, cconv_twist _ θ hθ a b j hj]
  calc ρ * ((2^(m+1) : ℕ) * (θ^j * nconv (2^(m+1)) a b j)) =
      ρ * (θ^j * (2^(m+1) : ℕ)) * nconv (2^(m+1)) a b j := by ring
    _ = _ := by rw [hρ, one_mul]

theorem dft_congr (n : ℕ) (ζ : R) {x y : ℕ → R} (h : ∀ i < n, x i = y i) (k : ℕ) :
    dft n ζ x k = dft n ζ y k :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

/-- Evaluating at `T` with `T^n = -1` turns products into negacyclic convolutions. -/
theorem nconv_mul (n : ℕ) (T : R) (hT : T ^ n = -1) (a b : ℕ → R) :
    (∑ i ∈ range n, a i * T^i) * (∑ i ∈ range n, b i * T^i) =
      ∑ j ∈ range n, nconv n a b j * T^j := by
  rw [sum_mul_sum]
  simp only [nconv, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i' hi' => ?_
  rw [mem_range] at hi hi'
  by_cases h : i + i' < n
  · rw [sum_eq_single (i + i')]
    · rw [ite_eq_left rfl]
      ring
    · intro j hj hne
      rw [mem_range] at hj
      rw [ite_eq_right (Ne.symm hne), ite_eq_right (by omega), zero_mul]
    · intro hn
      exact absurd (mem_range.2 h) hn
  · obtain ⟨r, hr⟩ : ∃ r, i + i' = r + n := ⟨i + i' - n, by omega⟩
    rw [sum_eq_single r]
    · rw [ite_eq_right (by omega), ite_eq_left hr]
      have e : T ^ i * T ^ i' = -T ^ r := by rw [← pow_add, hr, pow_add, hT]; ring
      calc a i * T ^ i * (b i' * T ^ i') = a i * b i' * (T ^ i * T ^ i') := by ring
        _ = -(a i * b i') * T ^ r := by rw [e]; ring
    · intro j hj hne
      rw [mem_range] at hj
      rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
    · intro hn
      exact absurd (mem_range.2 (by omega)) hn

/-- The products of index sum `j`, in the natural numbers. -/
def lowSum (n : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ i' ∈ range n, if i + i' = j then a i * b i' else 0

/-- The products of index sum `j + n`, which wrap with a sign change. -/
def highSum (n : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ range n, ∑ i' ∈ range n, if i + i' = j + n then a i * b i' else 0

theorem nconv_cast (n : ℕ) (hn : 0 < n) (a b : ℕ → ℕ) (j : ℕ) :
    nconv n (fun i => (a i : R)) (fun i => (b i : R)) j =
      (lowSum n a b j : R) - (highSum n a b j : R) := by
  simp only [nconv, lowSum, highSum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
  split_ifs with h₁ h₂ h₂ <;> first | omega | push_cast; ring

/-- At most one product per row of the convolution, so the two sums together
stay below `n` times the largest product. -/
theorem lowSum_add_highSum (n : ℕ) (a b : ℕ → ℕ) (j : ℕ) (hj : j < n) (B : ℕ)
    (ha : ∀ i < n, a i < 2^B) (hb : ∀ i < n, b i < 2^B) :
    lowSum n a b j + highSum n a b j < n * 2^(2*B) := by
  have row : ∀ i ∈ range n, (∑ i' ∈ range n, if i + i' = j then a i * b i' else 0) +
      (∑ i' ∈ range n, if i + i' = j + n then a i * b i' else 0) < 2^(2*B) := by
    intro i hi
    rw [mem_range] at hi
    rw [← sum_add_distrib]
    let g := if i ≤ j then j - i else j + n - i
    have hg : g < n := by unfold g; split_ifs <;> omega
    calc (∑ i' ∈ range n, ((if i + i' = j then a i * b i' else 0) +
          (if i + i' = j + n then a i * b i' else 0)))
        = ∑ i' ∈ range n, if i' = g then a i * b i' else 0 := by
          refine sum_congr rfl fun i' hi' => ?_
          rw [mem_range] at hi'
          unfold g
          split_ifs <;> omega
      _ = a i * b g := by rw [sum_ite_eq' (range n) g, ite_eq_left (mem_range.2 hg)]
      _ < 2^B * 2^B := Nat.mul_lt_mul'' (ha i hi) (hb g hg)
      _ = 2^(2*B) := by rw [← pow_add, two_mul]
  calc lowSum n a b j + highSum n a b j
      = ∑ i ∈ range n, ((∑ i' ∈ range n, if i + i' = j then a i * b i' else 0) +
          (∑ i' ∈ range n, if i + i' = j + n then a i * b i' else 0)) := by
        rw [sum_add_distrib]; rfl
    _ < ∑ _i ∈ range n, 2^(2*B) := sum_lt_sum_of_nonempty ⟨0, mem_range.2 (by omega)⟩ row
    _ = n * 2^(2*B) := by rw [sum_const_nat (fun _ _ => rfl), card_range]

end DyadicRank.Transform
