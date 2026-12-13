import MathProofs.DesignatedAntichainBalance.Perimeter
import Mathlib.Order.Interval.Finset.Fin

/-!
# Sharp one-sided exchangeable perimeter

For a sorted front of size `k` and a uniform middle of size `k`, the best possible
minimum forward bias of a mixture is exactly `k / (3k - 2)`. We give both a primal
mixture and the matching star bound on arbitrary finite mixtures. The primal still
beats one third after adding one unit of uniform mass.
-/

namespace DesignatedAntichainBalance

open Finset

private lemma front_sign {m : ℕ} (F : Finset (Fin m)) (i j : Fin m) :
    sortedPerimSign F ∅ i j = if i ∈ F then 1 else if j ∈ F then -1 else 0 := by
  by_cases hi : i ∈ F <;> by_cases hj : j ∈ F <;> norm_num [sortedPerimSign, perimLevel, hi, hj]

/-- Unnormalized signed numerator on a pair in a finite mixture of sorted fronts. -/
noncomputable def frontSum {m : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Finset (Fin m))
    (w : ι → ℝ) (i j : Fin m) : ℝ :=
  ∑ a ∈ s, w a * sortedPerimSign (F a) ∅ i j

/-- Weight `2k - 2` on the low block, and weight one on each front obtained by
adding a low label to the high block with its last label removed. In the final
inequality the extra unit of total mass has zero pair biases (uniform baseline). -/
theorem relaxed_front_witness {k : ℕ} (hk : 1 ≤ k) :
    ∃ (s : Finset (Fin (2 * k))) (F : Fin (2 * k) → Finset (Fin (2 * k)))
      (w : Fin (2 * k) → ℝ), (∀ a ∈ s, (F a).card = k ∧ 0 ≤ w a) ∧
      (∑ a ∈ s, w a) = 3 * (k : ℝ) - 2 ∧
      ∀ i j, i < j → (k : ℝ) ≤ frontSum s F w i j ∧
        1 / 3 < frontSum s F w i j / ((∑ a ∈ s, w a) + 1) := by
  let z : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  let L := Iio (⟨k, by omega⟩ : Fin (2 * k))
  let H := (univ \ L).erase z
  have hL (i : Fin (2 * k)) : i ∈ L ↔ i.val < k := by
    simp only [L, mem_Iio, Fin.lt_def]
  have hLcard : L.card = k := Fin.card_Iio _
  have hz : z ∉ L := by rw [hL]; dsimp [z]; omega
  have hHcard : H.card = k - 1 := by
    have hz' : z ∈ univ \ L := mem_sdiff.2 ⟨mem_univ _, hz⟩
    unfold H
    rw [card_erase_of_mem hz', card_sdiff_of_subset (subset_univ L),
      card_univ, Fintype.card_fin, hLcard]
    omega
  have hout {a : Fin (2 * k)} (ha : a ∈ L) : a ∉ H := by
    intro h
    exact (mem_sdiff.1 (mem_erase.1 h).2).2 ha
  let F := fun a => if a = z then L else insert a H
  let w := fun a => if a = z then 2 * (k : ℝ) - 2 else 1
  have hkn : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : (∑ a ∈ insert z L, w a) = 3 * (k : ℝ) - 2 := by
    have hwL : (∑ a ∈ L, w a) = ∑ _a ∈ L, (1 : ℝ) :=
      sum_congr rfl fun a ha => ite_eq_right (ne_of_mem_of_not_mem ha hz)
    rw [sum_insert hz, hwL]
    simp [w, hLcard]
    ring
  refine ⟨insert z L, F, w, ?_, hw, ?_⟩
  · intro a ha
    rcases mem_insert.1 ha with rfl | ha
    · simp only [F, w, ↓reduceIte, hLcard, true_and]
      linarith
    · have hne := ne_of_mem_of_not_mem ha hz
      simp only [F, w, hne, ↓reduceIte, card_insert_of_notMem (hout ha), hHcard]
      exact ⟨by omega, by norm_num⟩
  intro i j hij
  have hexp : frontSum (insert z L) F w i j =
      (2 * (k : ℝ) - 2) * sortedPerimSign L ∅ i j +
      ∑ a ∈ L, sortedPerimSign (insert a H) ∅ i j := by
    rw [frontSum, sum_insert hz]
    simp only [F, w, ↓reduceIte]
    congr 1
    exact sum_congr rfl fun a ha => by simp [ne_of_mem_of_not_mem ha hz]
  have hnum : (k : ℝ) ≤ frontSum (insert z L) F w i j := by
    rw [hexp, front_sign L]
    by_cases hi : i ∈ L
    · rw [ite_eq_left hi]
      by_cases hj : j ∈ L
      · have hs : (∑ a ∈ L, ((if a = i then (1 : ℝ) else 0) -
            (if a = j then (1 : ℝ) else 0))) ≤ ∑ a ∈ L, sortedPerimSign (insert a H) ∅ i j := by
          refine sum_le_sum fun a _ => ?_
          rw [front_sign]
          simp only [mem_insert, hout hi, hout hj, or_false]
          split_ifs <;> first | linarith | grind
        rw [sum_sub_distrib] at hs
        simp [hi, hj] at hs
        have htwo : (2 : ℝ) ≤ k := by
          have := (hL j).1 hj
          exact_mod_cast (show 2 ≤ k by omega)
        linarith
      · have hs : (∑ a ∈ L, ((if a = i then (2 : ℝ) else 0) - 1)) ≤
            ∑ a ∈ L, sortedPerimSign (insert a H) ∅ i j := by
          refine sum_le_sum fun a _ => ?_
          rw [front_sign]
          by_cases he : a = i
          · norm_num [he]
          · rw [ite_eq_right he]; split_ifs <;> norm_num
        rw [sum_sub_distrib] at hs
        simp [hi, hLcard] at hs
        linarith
    · have hj : j ∉ L := by rw [hL] at hi ⊢; omega
      have hiz : i ≠ z := by intro he; have := congrArg Fin.val he; dsimp [z] at this; omega
      have hiH : i ∈ H := mem_erase.2 ⟨hiz, mem_sdiff.2 ⟨mem_univ _, hi⟩⟩
      have hs : (∑ a ∈ L, sortedPerimSign (insert a H) ∅ i j) = (k : ℝ) := by
        simp [front_sign, hiH, hLcard]
      simp [hi, hj, hs]
  refine ⟨hnum, ?_⟩
  rw [hw, lt_div_iff₀ (by linarith : (0 : ℝ) < 3 * k - 2 + 1)]
  linarith

/-- One unit on each arc into the penultimate label, and `k` units on the final arc.
The total score of any single sorted front is at most `k`. -/
private lemma star_score {k : ℕ} (b c : Fin (2 * k))
    (hb : b.val = 2 * k - 2) (F : Finset (Fin (2 * k))) (hF : F.card = k) :
    (∑ i ∈ Iio b, sortedPerimSign F ∅ i b) + k * sortedPerimSign F ∅ b c ≤ (k : ℝ) := by
  have hcnt : (∑ i ∈ Iio b, if i ∈ F then (1 : ℝ) else 0) = ((Iio b ∩ F).card : ℝ) := by
    rw [sum_boole, filter_mem_eq_inter]
  by_cases h : b ∈ F
  · have hlt : (Iio b ∩ F).card < k := by
      refine lt_of_lt_of_eq ?_ hF
      exact card_lt_card ⟨inter_subset_right, fun hs => (lt_irrefl b)
        (mem_Iio.1 (mem_inter.1 (hs h)).1)⟩
    have hbound : ((Iio b ∩ F).card : ℝ) + 1 ≤ k := by
      exact_mod_cast (show (Iio b ∩ F).card + 1 ≤ k by omega)
    have hcard : ((Iio b).card : ℝ) = 2 * k - 2 := by
      rw [Fin.card_Iio, hb, Nat.cast_sub (by omega : 2 ≤ 2 * k)]
      norm_num
    have hsum : (∑ i ∈ Iio b, sortedPerimSign F ∅ i b) =
        ∑ i ∈ Iio b, (2 * (if i ∈ F then (1 : ℝ) else 0) - 1) := by
      refine sum_congr rfl fun i _ => ?_
      rw [front_sign, ite_eq_left h]
      split_ifs <;> norm_num
    rw [hsum, sum_sub_distrib, ← mul_sum, hcnt, sum_const, nsmul_eq_mul, hcard,
      front_sign, ite_eq_left h]
    linarith
  · have hbound : ((Iio b ∩ F).card : ℝ) ≤ k := by
      exact_mod_cast ((card_le_card inter_subset_right).trans hF.le : (Iio b ∩ F).card ≤ k)
    simp only [front_sign, h, ↓reduceIte, hcnt]
    split_ifs <;> linarith

/-- The dual bound on every finite mixture. Together with `relaxed_front_witness` it
identifies the optimal minimum signed bias on `2k` labels before uniform dilution. -/
theorem relaxed_front_upper {k : ℕ} (hk : 1 ≤ k) {ι : Type*}
    (s : Finset ι) (F : ι → Finset (Fin (2 * k))) (w : ι → ℝ)
    (hF : ∀ a ∈ s, (F a).card = k) (hw : ∀ a ∈ s, 0 ≤ w a) :
    ∃ i j, i < j ∧ (3 * (k : ℝ) - 2) * frontSum s F w i j ≤ k * ∑ a ∈ s, w a := by
  let b : Fin (2 * k) := ⟨2 * k - 2, by omega⟩
  let c : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  have hbc : b < c := by rw [Fin.lt_def]; dsimp [b, c]; omega
  have hcard : ((Iio b).card : ℝ) = 2 * k - 2 := by
    rw [Fin.card_Iio, show b.val = 2 * k - 2 from rfl, Nat.cast_sub (by omega : 2 ≤ 2 * k)]
    norm_num
  have htotal : (∑ i ∈ Iio b, frontSum s F w i b) + k * frontSum s F w b c ≤
      k * ∑ a ∈ s, w a := by
    unfold frontSum
    rw [sum_comm, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [← mul_sum, mul_left_comm (k : ℝ) (w a), ← mul_add, mul_comm (k : ℝ) (w a)]
    exact mul_le_mul_of_nonneg_left (star_score b c rfl _ (hF a ha)) (hw a ha)
  by_contra! hn
  let W := (k : ℝ) * ∑ a ∈ s, w a
  let d := 3 * (k : ℝ) - 2
  have hstar : (∑ _i ∈ Iio b, W) ≤ ∑ i ∈ Iio b, d * frontSum s F w i b :=
    sum_le_sum fun i hi => (hn i b (mem_Iio.1 hi)).le
  rw [sum_const, nsmul_eq_mul, hcard, ← mul_sum] at hstar
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hedge := mul_lt_mul_of_pos_left (hn b c hbc) (by linarith : (0 : ℝ) < k)
  have hmul := mul_le_mul_of_nonneg_left htotal (by linarith : 0 ≤ 3 * (k : ℝ) - 2)
  dsimp only [W, d] at hstar
  linarith only [hstar, hedge, hmul]

end DesignatedAntichainBalance
