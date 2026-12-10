import MathProofs.PosetSharedMiddle.ACPP.Packed
import MathProofs.PosetSharedMiddle.ACPP.LogConcave

/-!
# The packing lemma for sequences

[BFT95, Lemma 2.2] ([KS84, §3]): for a pair of sequences satisfying [BFT95, (2.1)–(2.6)]
there is a packed pair with the same `B = ∑ b_i` and `θ = b₁/B` and height no greater. Read
literally, with (2.5)–(2.6) only for `i ≥ 2`, the statement is false (see `KSPacking`). With
the log-concavity (2.6) from `i = 1`, as [FT93, Thm 2.4] states it, and the linear inequality
(2.5) `a_{i+1} ≤ a_i + a_{i+2}` from `i = 1`, as [FT93, Lemma 2.3] states it, required for `a`
only, the comparison of heights is proved here for finitely supported sequences: every packed
pair with these parameters has height at most that of the sequences
(`IsPacked.seqHeight_le_of_isLCSeq`). A packed pair exists when `B(1 + 2θ) ≤ 1`
(`exists_isPacked`, with `exists_packLevel`), for instance when `B ≤ 1/3`. [BFT95] takes
Lemma 2.2 from [KS84] without proof; [KS84] was not consulted, and the proof here was written
without it.

* `exists_isPacked`: every `(q, u)` on a level has a packed pair, the converse of
  `IsPacked.exists_level`.
* `IsLCSeq.sum_mul_le_sq_div`: a log-concave `b` has `∑ i b_i ≤ B²/b₁`, the value of the
  geometric sequence `b_i = b₁ (1 - b₁/B)^{i-1}` with the same `b₁` and `B`.
* `IsPacked.seqHeight_le`: if `a ≥ 0` has total `1 - q`, `a_i ≤ qu(1+u)^{i-1}` and satisfies
  the linear inequality, then every tail sum `∑_{i ≥ j} a_i` is at least the tail sum of the
  packed sequence, so `∑ i a_i - q/u` is at least the height of the packed pair. Up to the
  packed index `k` the packed sequence is the largest allowed; at `j = k + 2` the linear
  inequality at `k` bounds `a_{k+1}`.
-/

namespace PosetSharedMiddle

open Finset

/-- `∑_{i=1}^k q u (1+u)^{i-1} = q ((1+u)^k - 1)`. -/
theorem sum_Icc_eq_of_geom {q u : ℝ} {a : ℕ → ℝ} {k : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ k → a i = q * u * (1 + u) ^ (i - 1)) :
    ∑ i ∈ Icc 1 k, a i = q * ((1 + u) ^ k - 1) := by
  rw [sum_Icc_one_eq, ← sum_range_mul_pow_eq, mul_sum]
  exact sum_congr rfl fun j hj => by
    rw [ha (j + 1) (by omega) (by have := mem_range.mp hj; omega), Nat.add_sub_cancel]
    ring

/-! ### Packed pairs exist -/

/-- **Every level carries a packed pair**: on level `2m`, case (ii) with `k = m + 1`; on level
`2m + 1`, case (i) with `k = m + 2` ([BFT95, (2.7)–(2.8)]). -/
theorem exists_isPacked {l : ℕ} {q u : ℝ} (hq : 0 < q) (hu : 0 < u) (hu1 : u ≤ 1)
    (hl : PackLevel l q u) : ∃ a b : ℕ → ℝ, IsPacked q u a b := by
  obtain ⟨hl1, hl2⟩ := hl
  have hu' : (0 : ℝ) < 1 + u := by linarith
  have hb0 : ∀ i : ℕ, 0 ≤ q * u * (1 - u) ^ (i - 1) := fun i =>
    mul_nonneg (mul_nonneg hq.le hu.le) (pow_nonneg (by linarith) _)
  have hp1 : ∀ n : ℕ, (1 + u) ^ (n + 1) = (1 + u) ^ n * (1 + u) := fun n => pow_succ _ _
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' l
  · -- Level `2m`: case (ii) with `k = m + 1`, `a_{k+1} = (R + a_k)/2`, `a_{k+2} = (R - a_k)/2`.
    rw [packLam_even] at hl1
    rw [packLam_odd] at hl2
    have hXm : 0 < (1 + u) ^ m := pow_pos hu' m
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 1 - q * (1 + u) ^ (m + 1) := ⟨_, rfl⟩
    obtain ⟨ak, hakdef⟩ : ∃ ak : ℝ, ak = q * u * (1 + u) ^ m := ⟨_, rfl⟩
    have hak : 0 < ak := by rw [hakdef]; positivity
    have hR1 : ak ≤ R := by rw [hR, hakdef, hp1 m]; nlinarith
    have hR2 : R ≤ (1 + 2 * u) * ak := by rw [hR, hakdef, hp1 m]; nlinarith
    set a : ℕ → ℝ := fun i => if i ≤ m + 1 then q * u * (1 + u) ^ (i - 1)
      else if i ≤ m + 2 then (R + ak) / 2 else if i ≤ m + 3 then (R - ak) / 2 else 0 with hadef
    have hA : ∀ i, i ≤ m + 1 → a i = q * u * (1 + u) ^ (i - 1) := fun i h => by
      simp only [hadef, h, ↓reduceIte]
    have hB : ∀ i, m + 1 < i → i ≤ m + 2 → a i = (R + ak) / 2 := fun i h1 h2 => by
      simp only [hadef, show ¬ (i ≤ m + 1) by omega, h2, ↓reduceIte]
    have hC : ∀ i, m + 2 < i → i ≤ m + 3 → a i = (R - ak) / 2 := fun i h1 h2 => by
      simp only [hadef, show ¬ (i ≤ m + 1) by omega, show ¬ (i ≤ m + 2) by omega, h2,
        ↓reduceIte]
    have hD : ∀ i, m + 3 < i → a i = 0 := fun i h => by
      simp only [hadef, show ¬ (i ≤ m + 1) by omega, show ¬ (i ≤ m + 2) by omega,
        show ¬ (i ≤ m + 3) by omega, ↓reduceIte]
    have hk : a (m + 1) = ak := by rw [hA _ le_rfl, Nat.add_sub_cancel, hakdef]
    refine ⟨a, fun i => q * u * (1 - u) ^ (i - 1), hq, hu, hu1, fun i _ => ⟨?_, hb0 i⟩, m + 1,
      by omega, fun i _ => rfl, fun i _ hik => hA i hik, ?_, fun i hi => hD i (by omega),
      Or.inr ⟨?_, ?_, ?_⟩⟩
    · rcases Nat.lt_or_ge (m + 1) i with h1 | h1
      · rcases Nat.lt_or_ge (m + 2) i with h2 | h2
        · rcases Nat.lt_or_ge (m + 3) i with h3 | h3
          · rw [hD i h3]
          · rw [hC i h2 h3]
            linarith
        · rw [hB i h1 h2]
          linarith
      · rw [hA i h1]
        positivity
    · rw [sum_Icc_eq_of_geom fun i _ h => hA i h, hB (m + 1 + 1) (by omega) (by omega),
        hC (m + 1 + 2) (by omega) (by omega), hR]
      ring
    · rw [hB (m + 1 + 1) (by omega) (by omega), hC (m + 1 + 2) (by omega) (by omega), hk]
      ring
    · rw [hB (m + 1 + 1) (by omega) (by omega), hk, one_le_div₀ hak]
      linarith
    · rw [hB (m + 1 + 1) (by omega) (by omega), hk, div_le_iff₀ hak]
      linarith
  · -- Level `2m + 1`: case (i) with `k = m + 2`, `a_{k+1} = R`, `a_{k+2} = 0`.
    rw [packLam_odd] at hl1
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, packLam_even, hp1] at hl2
    have hXm : 0 < (1 + u) ^ m := pow_pos hu' m
    have hp2 : (1 + u) ^ (m + 2) = (1 + u) ^ m * (1 + u) ^ 2 := pow_add _ _ _
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 1 - q * (1 + u) ^ (m + 2) := ⟨_, rfl⟩
    obtain ⟨ak, hakdef⟩ : ∃ ak : ℝ, ak = q * u * (1 + u) ^ (m + 1) := ⟨_, rfl⟩
    have hak : 0 < ak := by rw [hakdef]; positivity
    have hR0 : u * ak ≤ R * (1 + u) := by
      rw [hR, hakdef, hp2, hp1 m]
      nlinarith [mul_le_mul_of_nonneg_left hl1 hu'.le]
    have hR1 : R ≤ ak := by
      rw [hR, hakdef, hp2, hp1 m]
      nlinarith
    have hRnn : 0 ≤ R := by
      have := lt_of_lt_of_le (mul_pos hu hak) hR0
      nlinarith
    set a : ℕ → ℝ := fun i => if i ≤ m + 2 then q * u * (1 + u) ^ (i - 1)
      else if i ≤ m + 3 then R else 0 with hadef
    have hA : ∀ i, i ≤ m + 2 → a i = q * u * (1 + u) ^ (i - 1) := fun i h => by
      simp only [hadef, h, ↓reduceIte]
    have hB : ∀ i, m + 2 < i → i ≤ m + 3 → a i = R := fun i h1 h2 => by
      simp only [hadef, show ¬ (i ≤ m + 2) by omega, h2, ↓reduceIte]
    have hD : ∀ i, m + 3 < i → a i = 0 := fun i h => by
      simp only [hadef, show ¬ (i ≤ m + 2) by omega, show ¬ (i ≤ m + 3) by omega,
        ↓reduceIte]
    have hk : a (m + 2) = ak := by rw [hA _ le_rfl, show m + 2 - 1 = m + 1 by omega, hakdef]
    refine ⟨a, fun i => q * u * (1 - u) ^ (i - 1), hq, hu, hu1, fun i _ => ⟨?_, hb0 i⟩, m + 2,
      by omega, fun i _ => rfl, fun i _ hik => hA i hik, ?_, fun i hi => hD i (by omega),
      Or.inl ⟨by omega, hD _ (by omega), ?_, ?_⟩⟩
    · rcases Nat.lt_or_ge (m + 2) i with h1 | h1
      · rcases Nat.lt_or_ge (m + 3) i with h2 | h2
        · rw [hD i h2]
        · rw [hB i h1 h2]
          exact hRnn
      · rw [hA i h1]
        positivity
    · rw [sum_Icc_eq_of_geom fun i _ h => hA i h, hB (m + 2 + 1) (by omega) (by omega),
        hD (m + 2 + 2) (by omega), hR]
      ring
    · rw [hB (m + 2 + 1) (by omega) (by omega), hk, div_le_div_iff₀ hu' hak]
      linarith
    · rw [hB (m + 2 + 1) (by omega) (by omega), hk, div_le_one₀ hak]
      exact hR1

/-! ### The comparison -/

/-- **`∑ i b_i ≤ B²/b₁`** for a log-concave `b`: with `T = B - b₁`, log-concavity gives
`b₂ ≥ b₁ T / B` (`IsLCSeq.mul_tail_le`) and `∑ i b_i ≤ b₁ + T + T²/b₂`
(`IsLCSeq.sum_mul_le`). -/
theorem IsLCSeq.sum_mul_le_sq_div {b : ℕ → ℝ} (hb : IsLCSeq b) {N : ℕ}
    (hbN : ∀ i, N ≤ i → b i = 0) (hb1 : 0 < b 1) :
    ∑ i ∈ Ico 1 N, (i : ℝ) * b i ≤ (∑ i ∈ Ico 1 N, b i) ^ 2 / b 1 := by
  have hN : 1 < N := by
    by_contra h
    exact hb1.ne' (hbN 1 (by omega))
  have hB : ∑ i ∈ Ico 1 N, b i = b 1 + tailSum b N 2 := tailSum_eq_add b hN
  have hT := hb.tailSum_nonneg N 2
  rw [hB, le_div_iff₀ hb1]
  rcases (hb.nonneg 2).lt_or_eq with h2 | h2
  · have h1 := hb.sum_mul_le h2 hbN
    have hm := hb.mul_tail_le N (k := 1) (l := 2) le_rfl (by norm_num) 0
    have hm' : b 1 * tailSum b N 2 ≤ b 2 * (b 1 + tailSum b N 2) := by
      have e : tailSum b N 1 = b 1 + tailSum b N 2 := tailSum_eq_add b hN
      simpa only [add_zero, e] using hm
    have hq : tailSum b N 2 ^ 2 / b 2 * b 1 ≤ tailSum b N 2 * (b 1 + tailSum b N 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2]
      linarith [mul_le_mul_of_nonneg_left hm' hT]
    linarith [mul_le_mul_of_nonneg_right h1 hb1.le]
  · rw [hb.sum_mul_of_two_eq_zero h2.symm hbN]
    nlinarith

/-- The tail sum from `j` is the total minus the sum below `j`. -/
theorem tailSum_eq_sub (f : ℕ → ℝ) {M j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ M) :
    tailSum f M j = tailSum f M 1 - ∑ i ∈ Ico 1 j, f i := by
  unfold tailSum
  rw [← sum_Ico_consecutive f h1 hj]
  ring

/-- **The packed pair has the least height** among sequences `a` with total `1 - q`,
`a_i ≤ qu(1+u)^{i-1}` and `a_{i+1} ≤ a_i + a_{i+2}`, against `∑ i b_i = q/u`. -/
theorem IsPacked.seqHeight_le {q u : ℝ} {a' b' : ℕ → ℝ} (hP : IsPacked q u a' b')
    {a : ℕ → ℝ} {N : ℕ} (ha0 : ∀ i, 0 ≤ a i) (haN : ∀ i, N ≤ i → a i = 0)
    (hsum : ∑ i ∈ Ico 1 N, a i = 1 - q)
    (hgeom : ∀ i, 1 ≤ i → a i ≤ q * u * (1 + u) ^ (i - 1))
    (h25 : ∀ i, 1 ≤ i → a (i + 1) ≤ a i + a (i + 2)) :
    seqHeight a' b' ≤ ∑ i ∈ Ico 1 N, (i : ℝ) * a i - q / u := by
  obtain ⟨-, hu0, hu1, -, k, hk, hb, ha, hsum', hzero, hcase⟩ := hP
  set M := N + k + 3 with hM
  -- The height of the packed pair.
  have hA : HasSum (fun i : ℕ => (i : ℝ) * a' i) (∑ i ∈ range M, (i : ℝ) * a' i) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [mem_range, not_lt] at hi
      rw [hzero i (by omega), mul_zero]
  have hH : seqHeight a' b' = (∑ i ∈ range M, (i : ℝ) * a' i) - q / u := by
    unfold seqHeight
    simp_rw [mul_sub]
    exact (hA.sub (hasSum_mul_geom hu0 hu1 hb)).tsum_eq
  have hr : ∑ i ∈ range M, (i : ℝ) * a' i = ∑ i ∈ Ico 1 M, (i : ℝ) * a' i := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < M)]
    simp
  have hN : ∑ i ∈ Ico 1 N, (i : ℝ) * a i = ∑ i ∈ Ico 1 M, (i : ℝ) * a i := by
    refine sum_subset (Ico_subset_Ico_right (by omega)) fun i hi hni => ?_
    rw [mem_Ico] at hi hni
    rw [haN i (by omega), mul_zero]
  rw [hH, hr, hN, sum_mul_eq_sum_tailSum, sum_mul_eq_sum_tailSum]
  suffices h : ∀ j ∈ Ico 1 M, tailSum a' M j ≤ tailSum a M j by
    linarith [sum_le_sum h]
  -- The totals.
  have hTa : tailSum a M 1 = 1 - q := by
    rw [← hsum]
    exact (sum_subset (Ico_subset_Ico_right (by omega)) fun i hi hni => by
      rw [mem_Ico] at hi hni
      exact haN i (by omega)).symm
  have hzero' : ∀ j, k + 3 ≤ j → tailSum a' M j = 0 := fun j hj =>
    sum_eq_zero fun i hi => hzero i (by rw [mem_Ico] at hi; omega)
  have hTa'2 : tailSum a' M (k + 2) = a' (k + 2) := by
    have e : tailSum a' M (k + 2) = a' (k + 2) + tailSum a' M (k + 3) :=
      tailSum_eq_add a' (by omega)
    rw [e, hzero' (k + 3) le_rfl, add_zero]
  have hTa'1 : tailSum a' M (k + 1) = a' (k + 1) + a' (k + 2) := by
    have e : tailSum a' M (k + 1) = a' (k + 1) + tailSum a' M (k + 2) :=
      tailSum_eq_add a' (by omega)
    rw [e, hTa'2]
  have hIcc : Ico 1 (k + 1) = Icc 1 k := by
    ext i
    simp only [mem_Ico, mem_Icc]
    omega
  have hTa' : tailSum a' M 1 = 1 - q := by
    have e := tailSum_eq_sub a' (M := M) (j := k + 1) (by omega) (by omega)
    rw [hTa'1, hIcc] at e
    linarith
  -- Below the packed index, the packed sequence is the largest allowed.
  have hle : ∀ j, j ≤ k + 1 → ∑ i ∈ Ico 1 j, a i ≤ ∑ i ∈ Ico 1 j, a' i := fun j hj =>
    sum_le_sum fun i hi => by
      rw [mem_Ico] at hi
      rw [ha i hi.1 (by omega)]
      exact hgeom i hi.1
  intro j hj
  rw [mem_Ico] at hj
  rcases Nat.lt_or_ge j (k + 2) with hjk | hjk
  · rw [tailSum_eq_sub a' hj.1 hj.2.le, tailSum_eq_sub a hj.1 hj.2.le, hTa, hTa']
    linarith [hle j (by omega)]
  rcases Nat.lt_or_ge j (k + 3) with hjk' | hjk'
  · obtain rfl : j = k + 2 := by omega
    rw [hTa'2]
    have e2 : tailSum a M (k + 2) = a (k + 2) + tailSum a M (k + 3) := tailSum_eq_add a (by omega)
    have hT3 : 0 ≤ tailSum a M (k + 3) := sum_nonneg fun i _ => ha0 i
    rcases hcase with ⟨-, hz, -, -⟩ | ⟨hii, -, -⟩
    · rw [hz]
      linarith [ha0 (k + 2)]
    · -- `2 a'_{k+2} = T'_{k+1} - a'_k ≤ T_{k+1} - a_k ≤ 2 T_{k+2}`.
      have e1 : tailSum a M (k + 1) = a (k + 1) + tailSum a M (k + 2) :=
        tailSum_eq_add a (by omega)
      have hT1 := tailSum_eq_sub a (M := M) (j := k + 1) (by omega) (by omega)
      have hT1' := tailSum_eq_sub a' (M := M) (j := k + 1) (by omega) (by omega)
      rw [hTa] at hT1
      rw [hTa'1, hTa'] at hT1'
      have hk' := ha k hk le_rfl
      have hgk := hgeom k hk
      have hl := hle (k + 1) le_rfl
      have h5 := h25 k hk
      linarith
  · rw [hzero' j hjk']
    exact sum_nonneg fun i _ => ha0 i

/-- **[BFT95, Lemma 2.2]** ([KS84, §3]), with (2.5) and (2.6) from `i = 1`. Let `a, b ≥ 0`
vanish from `N` on and satisfy [BFT95, (2.1)–(2.4)]: `a₁ = b₁` (2.1), no internal zeros
(2.2), `∑ a_i + ∑ b_i = 1` (2.3) and `a₂ + b₂ ≤ a₁ + b₁` (2.4); and, from `i = 1`,
`a_{i+1} ≤ a_i + a_{i+2}` ((2.5), for `a` only) and `a²_{i+1} ≥ a_i a_{i+2}`,
`b²_{i+1} ≥ b_i b_{i+2}` (2.6). Nonnegativity, (2.2) and (2.6) are `IsLCSeq`. Then every
packed pair with parameters `q = ∑ b_i` and `u = b₁/q` has height at most
`∑ i (a_i - b_i)`. -/
theorem IsPacked.seqHeight_le_of_isLCSeq {q u : ℝ} {a' b' : ℕ → ℝ} (hP : IsPacked q u a' b')
    {a b : ℕ → ℝ} (ha : IsLCSeq a) (hb : IsLCSeq b) {N : ℕ} (haN : ∀ i, N ≤ i → a i = 0)
    (hbN : ∀ i, N ≤ i → b i = 0) (hq : ∑ i ∈ Ico 1 N, b i = q) (hu : b 1 = q * u)
    (hsum : ∑ i ∈ Ico 1 N, a i + ∑ i ∈ Ico 1 N, b i = 1) (h11 : a 1 = b 1)
    (h24 : a 2 + b 2 ≤ a 1 + b 1) (h25 : ∀ i, 1 ≤ i → a (i + 1) ≤ a i + a (i + 2)) :
    seqHeight a' b' ≤ ∑ i ∈ Ico 1 N, (i : ℝ) * a i - ∑ i ∈ Ico 1 N, (i : ℝ) * b i := by
  have hq0 : 0 < q := hP.1
  have hu0 : 0 < u := hP.2.1
  have hb1 : 0 < b 1 := by rw [hu]; positivity
  -- `∑ i b_i ≤ q/u`.
  have hbsum : ∑ i ∈ Ico 1 N, (i : ℝ) * b i ≤ q / u := by
    have h := hb.sum_mul_le_sq_div hbN hb1
    rw [hq, hu] at h
    calc ∑ i ∈ Ico 1 N, (i : ℝ) * b i ≤ q ^ 2 / (q * u) := h
      _ = q / u := by rw [sq, mul_div_mul_left _ _ hq0.ne']
  -- `b₂ ≥ b₁ (1 - u)`, so `a₂ ≤ (1 + u) a₁`.
  have hN : 1 < N := by
    by_contra h
    exact hb1.ne' (hbN 1 (by omega))
  have hb2 : b 1 * (1 - u) ≤ b 2 := by
    have hm := hb.mul_tail_le N (k := 1) (l := 2) le_rfl (by norm_num) 0
    have e : tailSum b N 1 = b 1 + tailSum b N 2 := tailSum_eq_add b hN
    have e1 : tailSum b N 1 = q := hq
    simp only [add_zero] at hm
    rw [e1] at hm
    have hT : tailSum b N 2 = q - b 1 := by linarith
    rw [hT, hu] at hm
    rw [hu]
    nlinarith
  have ha2 : a 2 ≤ (1 + u) * a 1 := by
    rw [h11]
    linarith
  have hgeom : ∀ i, 1 ≤ i → a i ≤ q * u * (1 + u) ^ (i - 1) := fun i hi => by
    have h := ha.le_geom (by rw [h11]; exact hb1) ha2 i hi
    rwa [h11, hu] at h
  have h := hP.seqHeight_le ha.nonneg haN (by linarith) hgeom h25
  linarith

end PosetSharedMiddle
