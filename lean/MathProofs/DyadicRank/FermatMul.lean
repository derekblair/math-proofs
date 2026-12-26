import MathProofs.DyadicRank.FermatWords

/-! Multiplication modulo `2^(2^k)+1` by recursion on `k`, with the full-adder
count of `Bits`. From level four on, a word is cut into `n = 2^(half k)` pieces
of `L` bits. Piece `i` is weighted by `θ^i` in the ring modulo `2^K+1`, where
`K = 4L` and `θ` is a power of two with `θ^n = -1`. Two forward transforms, `n`
products at the inner level, one inverse transform and one shift per entry give
the negacyclic convolution of the pieces. Each entry is below `2^(K-1)` in
absolute value, so its sign is read from its top bits. Four interleaved words
then carry the entries back. Below level four the schoolbook routine
`Bits.times` is used. -/
namespace DyadicRank.Fermat
open Finset Bits Transform

/-- At level `k ≥ 4` a word is cut into `2^(half k)` pieces. -/
def half (k : ℕ) := k / 2 + 1

/-- The level of the pointwise products. -/
def inner (k : ℕ) := k - half k + 2

/-- The bits of the inner ring. -/
abbrev wid (k : ℕ) := 2^(inner k)

/-- The bits per piece. -/
abbrev len (k : ℕ) := 2^(k - half k)

/-- `θ = 2^(tw k)` has `θ^(2^(half k)) = 2^(wid k) = -1`. -/
abbrev tw (k : ℕ) := 2^(inner k - half k)

section level
variable {k : ℕ}

theorem half_lt (hk : 4 ≤ k) : half k + 1 ≤ k := by unfold half; omega

theorem inner_lt (hk : 4 ≤ k) : inner k < k := by unfold inner half; omega

theorem half_le_inner (hk : 4 ≤ k) : half k ≤ inner k := by unfold inner half; omega

theorem half_add_inner (hk : 4 ≤ k) : half k + inner k = k + 2 := by unfold inner half; omega

theorem pieces_len (hk : 4 ≤ k) : 2^(half k) * len k = 2^k := by
  rw [len, ← pow_add, Nat.add_sub_cancel' (by have := half_lt hk; omega)]

theorem wid_eq (hk : 4 ≤ k) : wid k = 4 * len k := by
  rw [wid, len, show inner k = (k - half k) + 2 by unfold inner; have := half_lt hk; omega,
    pow_add]
  ring

theorem tw_pieces (hk : 4 ≤ k) : tw k * 2^(half k) = wid k := by
  rw [tw, wid, ← pow_add, Nat.sub_add_cancel (half_le_inner hk)]

theorem pieces_wid (hk : 4 ≤ k) : 2^(half k) * wid k = 4 * 2^k := by
  rw [wid_eq hk, ← pieces_len hk]
  ring

theorem len_pos : 0 < len k := by positivity

theorem two_le_len (hk : 4 ≤ k) : 2 ≤ len k := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ k - half k by
    have := half_lt hk; omega)
  simpa using this

theorem le_two_pow (c : ℕ) (hc : 2 ≤ c) : c + 2 ≤ 2^c := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c _ ih => rw [pow_succ]; omega

/-- Room for a convolution entry of `n` products of two pieces, and its sign. -/
theorem entry_room (hk : 4 ≤ k) : half k + 2 * len k ≤ wid k - 1 := by
  have h₁ := le_two_pow (k - half k + 1) (by unfold half; omega)
  rw [pow_succ] at h₁
  have h₂ := wid_eq hk
  have h₃ : len k = 2^(k - half k) := rfl
  have : half k + 1 ≤ k - half k + 3 := by unfold half; omega
  omega

theorem pieces_le (hk : 4 ≤ k) : 2^(half k + 1) ≤ 2^k :=
  Nat.pow_le_pow_right (by decide) (half_lt hk)

theorem wid_le (hk : 4 ≤ k) : wid k ≤ 2^k := by
  rw [wid_eq hk, ← pieces_len hk]
  have : 4 ≤ 2^(half k) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ half k by unfold half; omega)
    simpa using this
  exact Nat.mul_le_mul_right _ this

end level

/-- Digits `d j < 2^B` placed `L` bits apart stay below `2^(B + nL)`. -/
theorem place_lt (L B : ℕ) (hL : 0 < L) (d : ℕ → ℕ) :
    ∀ n, (∀ j < n, d j < 2^B) → ∑ j ∈ range n, d j * 2^(j*L) < 2^(B + n*L)
  | 0, _ => by rw [sum_range_zero]; positivity
  | n+1, h => by
    rw [sum_range_succ]
    have ih := place_lt L B hL d n (fun j hj => h j (by omega))
    have h₁ : d n * 2^(n*L) < 2^B * 2^(n*L) :=
      Nat.mul_lt_mul_of_pos_right (h n (by omega)) (by positivity)
    have h₂ : 2^(B + n*L) * 2 ≤ 2^(B + (n+1)*L) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by rw [add_mul, one_mul]; omega)
    rw [← pow_add] at h₁
    omega

/-- The `L`-bit pieces of `x`, low piece first. -/
theorem digits_sum (L x : ℕ) :
    ∀ n, ∑ i ∈ range n, x / 2^(i*L) % 2^L * 2^(i*L) = x % 2^(n*L)
  | 0 => by simp [Nat.mod_one]
  | n+1 => by
    rw [sum_range_succ, digits_sum L x n, add_mul, one_mul, pow_add, Nat.mod_mul]
    ring

/-- The entries `j` with `j % 4 = r`, each placed at bit `j*L`. -/
def quarter (L n : ℕ) (d : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ j ∈ range n, if j % 4 = r then d j * 2^(j*L) else 0

/-- Place the entries in four words by `j % 4`, add the words and fold the sum
modulo `2^N+1`. For entries below `2^(4L)` the four words have no overlapping
bits, so placing is wiring. -/
def gather (N L W n : ℕ) (d : ℕ → ℕ) : ℕ × ℕ :=
  let s₁ := adc W (quarter L n d 0) (quarter L n d 1) 0
  let s₂ := adc W s₁.1 (quarter L n d 2) 0
  let s₃ := adc W s₂.1 (quarter L n d 3) 0
  let f := fold N s₃.1
  (f.1, s₁.2 + s₂.2 + s₃.2 + f.2)

theorem quarter_sum (L n : ℕ) (d : ℕ → ℕ) :
    quarter L n d 0 + quarter L n d 1 + quarter L n d 2 + quarter L n d 3 =
      ∑ j ∈ range n, d j * 2^(j*L) := by
  simp only [quarter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h | h | h | h <;>
    simp [h]

theorem gather_spec (N L W n : ℕ) (d : ℕ → ℕ) (hW : ∑ j ∈ range n, d j * 2^(j*L) < 2^W)
    (hN : (∑ j ∈ range n, d j * 2^(j*L)) / 2^N < 2^N + 1) :
    gather N L W n d =
      (((∑ j ∈ range n, d j * 2^(j*L) : ℕ) : ZMod (2^N+1)).val, 3 * W + 2 * (N+2)) := by
  have hq := quarter_sum L n d
  have e₁ := adc_spec W (quarter L n d 0) (quarter L n d 1) 0 (by omega) (by omega) (by norm_num)
  have e₂ := adc_spec W (quarter L n d 0 + quarter L n d 1 + 0) (quarter L n d 2) 0
    (by omega) (by omega) (by norm_num)
  have e₃ := adc_spec W (quarter L n d 0 + quarter L n d 1 + 0 + quarter L n d 2 + 0)
    (quarter L n d 3) 0 (by omega) (by omega) (by norm_num)
  have e₄ : quarter L n d 0 + quarter L n d 1 + 0 + quarter L n d 2 + 0 + quarter L n d 3 + 0 =
      ∑ j ∈ range n, d j * 2^(j*L) := by omega
  unfold gather
  simp only [e₁, e₂, e₃]
  rw [e₄, fold_spec N _ hN]
  congr 1
  omega

/-- A difference of two naturals with sum below `2^(K-1)`, read back with its sign. -/
theorem decode (K : ℕ) (hK : 1 ≤ K) (P Q : ℕ) (hPQ : P + Q < 2^(K-1)) :
    (if ((P : ZMod (2^K+1)) - Q).val < 2^(K-1) then ((P : ZMod (2^K+1)) - Q).val else 0) =
        P - Q ∧
      (if ((P : ZMod (2^K+1)) - Q).val < 2^(K-1) then 0
        else (0 - ((P : ZMod (2^K+1)) - Q)).val) = Q - P := by
  have hK2 : 2^K = 2 * 2^(K-1) := by rw [← pow_succ']; congr 1; omega
  by_cases h : Q ≤ P
  · have hz : ((P : ZMod (2^K+1)) - Q).val = P - Q := by
      rw [← Nat.cast_sub h, ZMod.val_cast_of_lt (by omega)]
    rw [hz, ite_eq_left (by omega), ite_eq_left (by omega)]
    exact ⟨rfl, by omega⟩
  · have hz : (P : ZMod (2^K+1)) - Q = -((Q - P : ℕ) : ZMod (2^K+1)) := by
      rw [Nat.cast_sub (by omega)]
      ring
    have hv : ((Q - P : ℕ) : ZMod (2^K+1)).val = Q - P := ZMod.val_cast_of_lt (by omega)
    have hne : ((Q - P : ℕ) : ZMod (2^K+1)) ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero] at hv
      omega
    have hzv : ((P : ZMod (2^K+1)) - Q).val = 2^K + 1 - (Q - P) := by
      rw [hz, ZMod.neg_val, ite_eq_right hne, hv]
    rw [hzv, ite_eq_right (by omega), ite_eq_right (by omega), hz, zero_sub, neg_neg, hv]
    exact ⟨by omega, rfl⟩

theorem cast_tsub {S : Type*} [CommRing S] (a b : ℕ) :
    ((a - b : ℕ) : S) - ((b - a : ℕ) : S) = (a : S) - (b : S) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    push_cast
    ring

/-- `shift` on a natural number below the modulus. -/
theorem shift_nat (K : ℕ) (hK : 0 < K) (e d : ℕ) (hd : d < 2^K + 1) :
    ((shift K e d).1 : ZMod (2^K+1)) = (d : ZMod (2^K+1)) * 2^e ∧ (shift K e d).2 ≤ 4 * (K+2) := by
  obtain ⟨h₁, h₂⟩ := shift_spec K hK e (d : ZMod (2^K+1))
  rw [ZMod.val_cast_of_lt hd] at h₁ h₂
  exact ⟨by rw [h₁, ZMod.natCast_zmod_val], h₂⟩

/-- The transform of length `2^m` at the root `2^σ` modulo `2^K+1`, by butterflies. -/
theorem fermat_fft (K : ℕ) (hK : 0 < K) (σ m : ℕ) (x : ℕ → ZMod (2^K+1))
    (hroot : m = 0 ∨ ((2 : ZMod (2^K+1)) ^ σ) ^ (2^(m-1)) = -1) :
    (∀ j < 2^m, (fft (butterfly K σ) 1 m x).1 j = dft (2^m) ((2 : ZMod (2^K+1)) ^ σ) x j) ∧
      (fft (butterfly K σ) 1 m x).2 ≤ 4 * m * 2^m * (K+2) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · have h := fft_spec (butterfly K σ) ((2 : ZMod (2^K+1)) ^ σ)
      (fun e u v => (butterfly_spec K hK σ e u v).1) m 1 x (by simpa using hroot) j hj
    simpa using h
  · have h := fft_cost (butterfly K σ) (8 * (K+2)) (fun e u v => (butterfly_spec K hK σ e u v).2)
      m 1 x
    have e : m * 2^m * (8 * (K+2)) = 2 * (4 * m * 2^m * (K+2)) := by ring
    omega

section stages
variable {k : ℕ}

theorem wid_pos : 0 < wid k := by positivity

theorem piece_lt (hk : 4 ≤ k) (x i : ℕ) : x / 2^(i * len k) % 2^(len k) < 2^(wid k) + 1 := by
  have h₁ := Nat.mod_lt (x / 2^(i * len k)) (show 0 < 2^(len k) by positivity)
  have h₂ : 2^(len k) ≤ 2^(wid k) :=
    Nat.pow_le_pow_right (by decide) (by rw [wid_eq hk]; have := @len_pos k; omega)
  omega

theorem root_neg (hk : 4 ≤ k) (c : ℕ) (hc : c % 2 = 1) :
    (((2 : ZMod (2^(wid k)+1)) ^ (2 * tw k * c)) ^ (2^(half k - 1))) = -1 := by
  have hm : 2 * 2^(half k - 1) = 2^(half k) := by
    rw [← pow_succ']; congr 1
  obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' + 1 := ⟨c / 2, by omega⟩
  rw [← pow_mul, show 2 * tw k * (2 * c' + 1) * 2^(half k - 1) =
      2 * wid k * c' + wid k by rw [← tw_pieces hk, ← hm]; ring,
    pow_add, pow_mul, two_pow_double, one_pow, one_mul, two_pow_eq]

/-- Weight piece `i` of `x` by `2^(tw k · i)` and transform at `2^(2 tw k)`. -/
def fwd (k x : ℕ) : (ℕ → ZMod (2^(wid k)+1)) × ℕ :=
  let F := fft (butterfly (wid k) (2 * tw k)) 1 (half k)
    (fun i => ((shift (wid k) (tw k * i) (x / 2^(i * len k) % 2^(len k))).1 :
      ZMod (2^(wid k)+1)))
  (F.1, ∑ i ∈ range (2^(half k)),
    (shift (wid k) (tw k * i) (x / 2^(i * len k) % 2^(len k))).2 + F.2)

theorem fwd_spec (hk : 4 ≤ k) (x : ℕ) :
    (∀ j < 2^(half k), (fwd k x).1 j =
      dft (2^(half k)) (((2 : ZMod (2^(wid k)+1)) ^ tw k) ^ 2)
        (fun i => ((2 : ZMod (2^(wid k)+1)) ^ tw k) ^ i *
          ((x / 2^(i * len k) % 2^(len k) : ℕ) : ZMod (2^(wid k)+1))) j) ∧
      (fwd k x).2 ≤ 2^(half k) * (4 * (wid k + 2)) + 4 * half k * 2^(half k) * (wid k + 2) := by
  have hroot : half k = 0 ∨ ((2 : ZMod (2^(wid k)+1)) ^ (2 * tw k)) ^ (2^(half k - 1)) = -1 :=
    Or.inr (by simpa using root_neg hk 1 rfl)
  obtain ⟨hv, hc⟩ := fermat_fft (wid k) wid_pos (2 * tw k) (half k)
    (fun i => ((shift (wid k) (tw k * i) (x / 2^(i * len k) % 2^(len k))).1 :
      ZMod (2^(wid k)+1))) hroot
  refine ⟨fun j hj => ?_, ?_⟩
  · simp only [fwd]
    rw [hv j hj, ← pow_mul, mul_comm (tw k) 2]
    refine dft_congr _ _ (fun i _ => ?_) j
    rw [(shift_nat (wid k) wid_pos _ _ (piece_lt hk x i)).1, ← pow_mul, mul_comm]
  · simp only [fwd]
    have hs : ∑ i ∈ range (2^(half k)),
        (shift (wid k) (tw k * i) (x / 2^(i * len k) % 2^(len k))).2 ≤
          2^(half k) * (4 * (wid k + 2)) := by
      calc _ ≤ ∑ _i ∈ range (2^(half k)), 4 * (wid k + 2) :=
            sum_le_sum fun i _ => (shift_nat (wid k) wid_pos _ _ (piece_lt hk x i)).2
        _ = _ := by rw [sum_const_nat (fun _ _ => rfl), card_range]
    omega

/-- The products of the entries, one call of `rec` each. -/
def pointwise (k : ℕ) (rec : ℕ → ℕ → ℕ × ℕ) (U V : ℕ → ZMod (2^(wid k)+1)) :
    (ℕ → ZMod (2^(wid k)+1)) × ℕ :=
  (fun j => ((rec (U j).val (V j).val).1 : ZMod (2^(wid k)+1)),
    ∑ j ∈ range (2^(half k)), (rec (U j).val (V j).val).2)

theorem pointwise_spec (rec : ℕ → ℕ → ℕ × ℕ) (c : ℕ)
    (hrec : ∀ u v : ZMod (2^(wid k)+1), (rec u.val v.val).1 = (u*v).val ∧ (rec u.val v.val).2 ≤ c)
    (U V : ℕ → ZMod (2^(wid k)+1)) :
    (∀ j, (pointwise k rec U V).1 j = U j * V j) ∧ (pointwise k rec U V).2 ≤ 2^(half k) * c := by
  refine ⟨fun j => ?_, ?_⟩
  · simp only [pointwise]
    rw [(hrec (U j) (V j)).1, ZMod.natCast_zmod_val]
  · calc _ ≤ ∑ _j ∈ range (2^(half k)), c := sum_le_sum fun j _ => (hrec (U j) (V j)).2
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl), card_range]

/-- Transform back at `2^(2 tw k (n-1))` and multiply entry `j` by the inverse of
`θ^j · n`, a power of two. -/
def bwd (k : ℕ) (Z : ℕ → ZMod (2^(wid k)+1)) : (ℕ → ℕ) × ℕ :=
  let D := fft (butterfly (wid k) (2 * tw k * (2^(half k) - 1))) 1 (half k) Z
  (fun j => (shift (wid k) (2 * wid k - (tw k * j + half k)) (D.1 j).val).1,
    D.2 + ∑ j ∈ range (2^(half k)), (shift (wid k) (2 * wid k - (tw k * j + half k)) (D.1 j).val).2)

theorem bwd_spec (hk : 4 ≤ k) (Z : ℕ → ZMod (2^(wid k)+1)) :
    (∀ j < 2^(half k), (bwd k Z).1 j =
      ((2 : ZMod (2^(wid k)+1)) ^ (2 * wid k - (tw k * j + half k)) *
        dft (2^(half k)) ((((2 : ZMod (2^(wid k)+1)) ^ tw k) ^ 2) ^ (2^(half k) - 1)) Z j).val) ∧
      (bwd k Z).2 ≤ 4 * half k * 2^(half k) * (wid k + 2) + 2^(half k) * (4 * (wid k + 2)) := by
  have hodd : (2^(half k) - 1) % 2 = 1 := by
    have : 2 ≤ 2^(half k) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ half k by unfold half; omega)
      simpa using this
    have h2 : 2 ∣ 2^(half k) := dvd_pow_self 2 (by unfold half; omega)
    omega
  have hroot : half k = 0 ∨
      ((2 : ZMod (2^(wid k)+1)) ^ (2 * tw k * (2^(half k) - 1))) ^ (2^(half k - 1)) = -1 :=
    Or.inr (root_neg hk _ hodd)
  obtain ⟨hv, hc⟩ := fermat_fft (wid k) wid_pos (2 * tw k * (2^(half k) - 1)) (half k) Z hroot
  refine ⟨fun j hj => ?_, ?_⟩
  · simp only [bwd]
    rw [(shift_spec (wid k) wid_pos _ _).1, hv j hj, mul_comm, ← pow_mul, ← pow_mul,
      show tw k * (2 * (2^(half k) - 1)) = 2 * tw k * (2^(half k) - 1) by ring]
  · simp only [bwd]
    have hs : ∑ j ∈ range (2^(half k)), (shift (wid k) (2 * wid k - (tw k * j + half k))
        ((fft (butterfly (wid k) (2 * tw k * (2^(half k) - 1))) 1 (half k) Z).1 j).val).2 ≤
          2^(half k) * (4 * (wid k + 2)) := by
      calc _ ≤ ∑ _j ∈ range (2^(half k)), 4 * (wid k + 2) :=
            sum_le_sum fun j _ => (shift_spec (wid k) wid_pos _ _).2
        _ = _ := by rw [sum_const_nat (fun _ _ => rfl), card_range]
    omega

/-- Read each entry with its sign from its top bits: entries below `2^(wid k - 1)`
are positive, the others negative with magnitude `2^(wid k) + 1 - v`. -/
def split (k : ℕ) (v : ℕ → ℕ) : (ℕ → ℕ) × (ℕ → ℕ) × ℕ :=
  (fun j => if v j < 2^(wid k - 1) then v j else 0,
   fun j => if v j < 2^(wid k - 1) then 0 else (minus (wid k + 1) (2^(wid k)+1) 0 (v j)).1,
   ∑ j ∈ range (2^(half k)), (minus (wid k + 1) (2^(wid k)+1) 0 (v j)).2)

theorem split_spec (v P Q : ℕ → ℕ)
    (hv : ∀ j < 2^(half k), v j = ((P j : ZMod (2^(wid k)+1)) - Q j).val)
    (hPQ : ∀ j < 2^(half k), P j + Q j < 2^(wid k - 1)) :
    (∀ j < 2^(half k), (split k v).1 j = P j - Q j ∧ (split k v).2.1 j = Q j - P j) ∧
      (split k v).2.2 = 2^(half k) * (2 * (wid k + 2)) := by
  have hm : ∀ j < 2^(half k), minus (wid k + 1) (2^(wid k)+1) 0 (v j) =
      ((0 - ((P j : ZMod (2^(wid k)+1)) - Q j)).val, 2 * (wid k + 2)) := by
    intro j hj
    have h := minus_spec (wid k + 1) (fermat_le (wid k)) (0 : ZMod (2^(wid k)+1))
      ((P j : ZMod (2^(wid k)+1)) - Q j)
    rw [ZMod.val_zero] at h
    rw [hv j hj, h]
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨d₁, d₂⟩ := decode (wid k) (Nat.one_le_two_pow) (P j) (Q j) (hPQ j hj)
    simp only [split]
    rw [hm j hj, hv j hj]
    exact ⟨d₁, d₂⟩
  · simp only [split]
    rw [sum_congr rfl fun j hj => by rw [hm j (mem_range.1 hj)], sum_const_nat (fun _ _ => rfl),
      card_range]

/-- Gather the positive and the negative entries and subtract. -/
def combine (k : ℕ) (pos neg : ℕ → ℕ) : ℕ × ℕ :=
  let P := gather (2^k) (len k) (2^k + wid k) (2^(half k)) pos
  let Q := gather (2^k) (len k) (2^k + wid k) (2^(half k)) neg
  let r := minus (2^k+1) (2^(2^k)+1) P.1 Q.1
  (r.1, P.2 + Q.2 + r.2)

theorem gather_fits (hk : 4 ≤ k) (d : ℕ → ℕ) (hd : ∀ j < 2^(half k), d j < 2^(wid k)) :
    gather (2^k) (len k) (2^k + wid k) (2^(half k)) d =
      (((∑ j ∈ range (2^(half k)), d j * 2^(j * len k) : ℕ) : ZMod (2^(2^k)+1)).val,
        3 * (2^k + wid k) + 2 * (2^k + 2)) := by
  have hlt := place_lt (len k) (wid k) len_pos d (2^(half k)) hd
  rw [pieces_len hk] at hlt
  have hw : 2^(wid k) ≤ 2^(2^k) := Nat.pow_le_pow_right (by decide) (wid_le hk)
  apply gather_spec
  · rwa [add_comm]
  · have : (∑ j ∈ range (2^(half k)), d j * 2^(j * len k)) / 2^(2^k) < 2^(wid k) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact hlt
    omega

theorem combine_spec (hk : 4 ≤ k) (pos neg : ℕ → ℕ)
    (hpos : ∀ j < 2^(half k), pos j < 2^(wid k)) (hneg : ∀ j < 2^(half k), neg j < 2^(wid k)) :
    (combine k pos neg).1 =
      (((∑ j ∈ range (2^(half k)), pos j * 2^(j * len k) : ℕ) : ZMod (2^(2^k)+1)) -
        ((∑ j ∈ range (2^(half k)), neg j * 2^(j * len k) : ℕ) : ZMod (2^(2^k)+1))).val ∧
      (combine k pos neg).2 = 6 * (2^k + wid k) + 6 * (2^k + 2) := by
  simp only [combine, gather_fits hk pos hpos, gather_fits hk neg hneg]
  rw [minus_spec (2^k+1) (fermat_le (2^k))]
  exact ⟨rfl, by ring⟩

/-- The cells of one level besides the pointwise products. -/
def over (k : ℕ) : ℕ :=
  12 * (half k * 2^(half k) * (wid k + 2)) + 14 * (2^(half k) * (wid k + 2)) +
    6 * (2^k + wid k) + 6 * (2^k + 2)

/-- One level for words below `2^(2^k)`, with `rec` for the products at level `inner k`. -/
def step (k : ℕ) (rec : ℕ → ℕ → ℕ × ℕ) (x y : ℕ) : ℕ × ℕ :=
  let A := fwd k x
  let B := fwd k y
  let C := pointwise k rec A.1 B.1
  let D := bwd k C.1
  let E := split k D.1
  let F := combine k E.1 E.2.1
  (F.1, A.2 + B.2 + C.2 + D.2 + E.2.2 + F.2)

theorem step_cost (hk : 4 ≤ k) (rec : ℕ → ℕ → ℕ × ℕ) (c : ℕ)
    (hrec : ∀ u v : ZMod (2^(wid k)+1), (rec u.val v.val).1 = (u*v).val ∧ (rec u.val v.val).2 ≤ c)
    (x y : ℕ) (hE : (split k (bwd k (pointwise k rec (fwd k x).1 (fwd k y).1).1).1).2.2 =
      2^(half k) * (2 * (wid k + 2)))
    (hF : (combine k (split k (bwd k (pointwise k rec (fwd k x).1 (fwd k y).1).1).1).1
      (split k (bwd k (pointwise k rec (fwd k x).1 (fwd k y).1).1).1).2.1).2 =
        6 * (2^k + wid k) + 6 * (2^k + 2)) :
    (step k rec x y).2 ≤ 2^(half k) * c + over k := by
  have hA := (fwd_spec hk x).2
  have hB := (fwd_spec hk y).2
  have hC := (pointwise_spec rec c hrec (fwd k x).1 (fwd k y).1).2
  have hD := (bwd_spec hk (pointwise k rec (fwd k x).1 (fwd k y).1).1).2
  simp only [step, over]
  have e₁ : 2^(half k) * (4 * (wid k + 2)) = 4 * (2^(half k) * (wid k + 2)) := by ring
  have e₂ : 4 * half k * 2^(half k) * (wid k + 2) = 4 * (half k * 2^(half k) * (wid k + 2)) := by
    ring
  have e₃ : 2^(half k) * (2 * (wid k + 2)) = 2 * (2^(half k) * (wid k + 2)) := by ring
  omega

theorem cast_place {S : Type*} [CommRing S] (L n : ℕ) (d : ℕ → ℕ) :
    ((∑ j ∈ range n, d j * 2^(j * L) : ℕ) : S) = ∑ j ∈ range n, (d j : S) * ((2 : S)^L)^j := by
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm L j]

/-- The signed entries, carried back with `2^(len k) = T` and `T^(2^(half k)) = -1`,
give the product. -/
theorem recombine (hk : 4 ≤ k) (x y : ℕ) (hx : x < 2^(2^k)) (hy : y < 2^(2^k)) (pos neg : ℕ → ℕ)
    (h : ∀ j < 2^(half k),
      pos j = lowSum (2^(half k)) (fun i => x / 2^(i * len k) % 2^(len k))
          (fun i => y / 2^(i * len k) % 2^(len k)) j -
        highSum (2^(half k)) (fun i => x / 2^(i * len k) % 2^(len k))
          (fun i => y / 2^(i * len k) % 2^(len k)) j ∧
      neg j = highSum (2^(half k)) (fun i => x / 2^(i * len k) % 2^(len k))
          (fun i => y / 2^(i * len k) % 2^(len k)) j -
        lowSum (2^(half k)) (fun i => x / 2^(i * len k) % 2^(len k))
          (fun i => y / 2^(i * len k) % 2^(len k)) j) :
    ((∑ j ∈ range (2^(half k)), pos j * 2^(j * len k) : ℕ) : ZMod (2^(2^k)+1)) -
        ((∑ j ∈ range (2^(half k)), neg j * 2^(j * len k) : ℕ) : ZMod (2^(2^k)+1)) =
      (x : ZMod (2^(2^k)+1)) * (y : ZMod (2^(2^k)+1)) := by
  set a : ℕ → ℕ := fun i => x / 2^(i * len k) % 2^(len k)
  set b : ℕ → ℕ := fun i => y / 2^(i * len k) % 2^(len k)
  set T : ZMod (2^(2^k)+1) := (2 : ZMod (2^(2^k)+1)) ^ len k
  have hT : T ^ (2^(half k)) = -1 := by
    rw [← pow_mul, mul_comm, pieces_len hk, two_pow_eq]
  have hd : ∀ z : ℕ, z < 2^(2^k) → (z : ZMod (2^(2^k)+1)) =
      ∑ i ∈ range (2^(half k)), ((z / 2^(i * len k) % 2^(len k) : ℕ) : ZMod (2^(2^k)+1)) * T^i := by
    intro z hz
    have e := digits_sum (len k) z (2^(half k))
    rw [pieces_len hk, Nat.mod_eq_of_lt hz] at e
    conv_lhs => rw [← e]
    exact cast_place (len k) (2^(half k)) _
  rw [cast_place, cast_place, ← sum_sub_distrib, hd x hx, hd y hy, nconv_mul _ T hT]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h₁, h₂⟩ := h j (mem_range.1 hj)
  rw [← sub_mul, h₁, h₂, cast_tsub, nconv_cast _ (by positivity)]

/-- After the inverse transform and the shift, entry `j` is the negacyclic
convolution entry of the pieces, as a difference of two natural sums. -/
theorem conv_value (hk : 4 ≤ k) (rec : ℕ → ℕ → ℕ × ℕ) (c : ℕ)
    (hrec : ∀ u v : ZMod (2^(wid k)+1), (rec u.val v.val).1 = (u*v).val ∧ (rec u.val v.val).2 ≤ c)
    (x y j : ℕ) (hj : j < 2^(half k)) :
    (bwd k (pointwise k rec (fwd k x).1 (fwd k y).1).1).1 j =
      ((lowSum (2^(half k)) (fun i => x / 2^(i * len k) % 2^(len k))
          (fun i => y / 2^(i * len k) % 2^(len k)) j : ZMod (2^(wid k)+1)) -
        (highSum (2^(half k)) (fun i => x / 2^(i * len k) % 2^(len k))
          (fun i => y / 2^(i * len k) % 2^(len k)) j : ZMod (2^(wid k)+1))).val := by
  rw [(bwd_spec hk _).1 j hj, ← nconv_cast _ (by positivity)]
  congr 1
  have hC : dft (2^(half k)) ((((2 : ZMod (2^(wid k)+1)) ^ tw k) ^ 2) ^ (2^(half k) - 1))
      (pointwise k rec (fwd k x).1 (fwd k y).1).1 j =
      dft (2^(half k)) ((((2 : ZMod (2^(wid k)+1)) ^ tw k) ^ 2) ^ (2^(half k) - 1))
        (fun i => dft (2^(half k)) (((2 : ZMod (2^(wid k)+1)) ^ tw k) ^ 2)
            (fun i => ((2 : ZMod (2^(wid k)+1)) ^ tw k) ^ i *
              ((x / 2^(i * len k) % 2^(len k) : ℕ) : ZMod (2^(wid k)+1))) i *
          dft (2^(half k)) (((2 : ZMod (2^(wid k)+1)) ^ tw k) ^ 2)
            (fun i => ((2 : ZMod (2^(wid k)+1)) ^ tw k) ^ i *
              ((y / 2^(i * len k) % 2^(len k) : ℕ) : ZMod (2^(wid k)+1))) i) j := by
    refine dft_congr _ _ (fun i hi => ?_) j
    rw [(pointwise_spec rec c hrec _ _).1 i, (fwd_spec hk x).1 i hi, (fwd_spec hk y).1 i hi]
  rw [hC]
  obtain ⟨m', hm'⟩ : ∃ m', half k = m' + 1 := ⟨half k - 1, by unfold half; omega⟩
  have hθ : ((2 : ZMod (2^(wid k)+1)) ^ tw k) ^ (2^(m'+1)) = -1 := by
    rw [← pow_mul, ← hm', tw_pieces hk, two_pow_eq]
  have h₁ : tw k * j < wid k := by
    rw [← tw_pieces hk]
    exact Nat.mul_lt_mul_of_pos_left hj (by positivity)
  have h₂ : half k < wid k := by
    have := Nat.lt_two_pow_self (n := half k)
    have := tw_pieces hk
    have : 1 ≤ tw k := Nat.one_le_two_pow
    nlinarith
  have hρ : (2 : ZMod (2^(wid k)+1)) ^ (2 * wid k - (tw k * j + half k)) *
      (((2 : ZMod (2^(wid k)+1)) ^ tw k) ^ j * ((2^(m'+1) : ℕ) : ZMod (2^(wid k)+1))) = 1 := by
    rw [← hm']
    push_cast
    rw [← pow_mul, ← pow_add, ← pow_add,
      show 2 * wid k - (tw k * j + half k) + (tw k * j + half k) = 2 * wid k by omega,
      two_pow_double]
  have key := nconv_eq m' ((2 : ZMod (2^(wid k)+1)) ^ tw k) hθ
    (fun i => ((x / 2^(i * len k) % 2^(len k) : ℕ) : ZMod (2^(wid k)+1)))
    (fun i => ((y / 2^(i * len k) % 2^(len k) : ℕ) : ZMod (2^(wid k)+1))) j
    (by rw [← hm']; exact hj) _ hρ
  rw [← hm'] at key
  exact key

/-- One level computes the product, for words below `2^(2^k)`. -/
theorem step_value (hk : 4 ≤ k) (rec : ℕ → ℕ → ℕ × ℕ) (c : ℕ)
    (hrec : ∀ u v : ZMod (2^(wid k)+1), (rec u.val v.val).1 = (u*v).val ∧ (rec u.val v.val).2 ≤ c)
    (x y : ℕ) (hx : x < 2^(2^k)) (hy : y < 2^(2^k)) :
    (step k rec x y).1 = ((x : ZMod (2^(2^k)+1)) * (y : ZMod (2^(2^k)+1))).val ∧
      (step k rec x y).2 ≤ 2^(half k) * c + over k := by
  have hPQ : ∀ j < 2^(half k),
      lowSum (2^(half k)) (fun i => x / 2^(i * len k) % 2^(len k))
          (fun i => y / 2^(i * len k) % 2^(len k)) j +
        highSum (2^(half k)) (fun i => x / 2^(i * len k) % 2^(len k))
          (fun i => y / 2^(i * len k) % 2^(len k)) j < 2^(wid k - 1) := by
    intro j hj
    have h := lowSum_add_highSum (2^(half k)) (fun i => x / 2^(i * len k) % 2^(len k))
      (fun i => y / 2^(i * len k) % 2^(len k)) j hj (len k)
      (fun i _ => Nat.mod_lt _ (by positivity)) (fun i _ => Nat.mod_lt _ (by positivity))
    rw [← pow_add] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (entry_room hk))
  obtain ⟨hs, hsc⟩ := split_spec (bwd k (pointwise k rec (fwd k x).1 (fwd k y).1).1).1 _ _
    (conv_value hk rec c hrec x y) hPQ
  have hw : 2^(wid k - 1) ≤ 2^(wid k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : ∀ j < 2^(half k),
      (split k (bwd k (pointwise k rec (fwd k x).1 (fwd k y).1).1).1).1 j < 2^(wid k) := by
    intro j hj
    rw [(hs j hj).1]
    have := hPQ j hj
    omega
  have hneg : ∀ j < 2^(half k),
      (split k (bwd k (pointwise k rec (fwd k x).1 (fwd k y).1).1).1).2.1 j < 2^(wid k) := by
    intro j hj
    rw [(hs j hj).2]
    have := hPQ j hj
    omega
  obtain ⟨hF, hFc⟩ := combine_spec hk _ _ hpos hneg
  refine ⟨?_, step_cost hk rec c hrec x y hsc hFc⟩
  simp only [step]
  rw [hF, recombine hk x y hx hy _ _ hs]

end stages

end DyadicRank.Fermat
